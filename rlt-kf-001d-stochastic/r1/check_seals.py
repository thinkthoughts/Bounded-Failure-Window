"""RLT-KF-001D-R1, criterion A3: everything frozen by r1/REGISTRATION.md is unchanged since the publication pin, and every published
SHA256SUMS verifies. Usage: python3 -I check_seals.py     last line "RESULT PASS" iff both hold"""
import hashlib
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PIN = "76c22b9ed40dcb89e796600d86cd87ac2100e85d"
D = "rlt-kf-001d-stochastic/"
OPEN = (D + "r1/", D + "evidence/r1-", D + "README.md", D + "REPORT.md", D + "scripts/check_exports.py", D + "scripts/reproduce.py")
VPS_MANIFEST = "7c9301e51ada2016fbdc5d570a045322ce6d71d4e7c1e4141dce0518100b45f2"

git = lambda *a: subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, check=True).stdout
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
changed = [l.split("\t") for l in git("diff", "--no-renames", "--name-status", PIN).splitlines()]
bad = [r for r in changed if not r[1].startswith(OPEN)]
for r in bad:
    print("FAIL ", *r)
print(f"{'PASS' if not bad else 'FAIL'}  against {PIN[:12]}: {len(changed)} files added or changed, {len(bad)} of them frozen")
ok = not bad
for path in ("lean", "rlt/registration.json", "REGISTRATION.md", "evidence/vps-acceptance", "evidence/run-ce86756"):
    then, now = (git("rev-parse", f"{c}:{D}{path}").strip() for c in (PIN, "HEAD"))
    ok &= then == now
    print(f"{'PASS' if then == now else 'FAIL'}  git object of {path}: {now}")
manifests = [l for l in git("ls-files").splitlines() if l.endswith("/SHA256SUMS")]
for m in manifests:
    rows = [l.split(maxsplit=1) for l in (ROOT / m).read_text("utf-8").splitlines()]
    wrong = [n for d, n in rows if not (p := (ROOT / m).parent / n.lstrip("*")).is_file() or sha(p) != d]
    ok &= bool(rows) and not wrong
    print(f"{'PASS' if rows and not wrong else 'FAIL'}  {m}: {len(rows) - len(wrong)} of {len(rows)} files verify")
vps = sha(ROOT / D / "evidence/vps-acceptance/SHA256SUMS")
ok &= vps == VPS_MANIFEST
print(f"{'PASS' if vps == VPS_MANIFEST else 'FAIL'}  manifest of the original VPS evidence: {vps}")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

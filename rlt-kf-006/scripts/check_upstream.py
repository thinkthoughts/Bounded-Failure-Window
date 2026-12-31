"""Show that this branch only adds files under rlt-kf-006/: nothing at the thesis commit 99ff3d16 and nothing at the accepted baseline
c1abcf0c (proofs, registrations, matrices, author readings, sealed evidence) is modified, deleted or renamed; that every published
SHA256SUMS verifies; that the registration commit holds no proof; and that REGISTRATION.md is unchanged above its change list since.
Usage: python3 -I check_upstream.py     last line "RESULT PASS" iff all comparisons are clean"""
import hashlib
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from targets import BASELINE_COMMIT, REGISTRATION_COMMIT, THESIS_COMMIT

git = lambda *a: subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, check=True).stdout
ok = True


def row(good, text):
    global ok
    ok &= bool(good)
    print(f"{'PASS' if good else 'FAIL'}  {text}")


for pin, allowed in ((THESIS_COMMIT, ("RLT-KF-001.md", "rlt-kf-001/", "rlt-kf-001c/", "rlt-kf-002/", "rlt-kf-003/", "rlt-kf-001d-stochastic/", "rlt-kf-004/", "rlt-kf-005/", "rlt-kf-006/")),
                     (BASELINE_COMMIT, ("rlt-kf-006/",))):
    rows = [l.split("\t") for l in git("diff", "--no-renames", "--name-status", pin).splitlines()]
    bad = [r for r in rows if r[0] != "A" or not r[1].startswith(allowed)]
    for r in bad:
        print("      ", *r)
    row(not bad, f"against {pin[:12]}: {len(rows)} files added, {len(bad)} changes outside {allowed}")
for m in (l for l in git("ls-files").splitlines() if l.endswith("/SHA256SUMS")):
    lines = [l.split(maxsplit=1) for l in (ROOT / m).read_text("utf-8").splitlines()]
    wrong = [n for d, n in lines if not (p := (ROOT / m).parent / n.lstrip("*")).is_file() or hashlib.sha256(p.read_bytes()).hexdigest() != d]
    row(lines and not wrong, f"{m}: {len(lines) - len(wrong)} of {len(lines)} files verify")
files = git("ls-tree", "-r", "--name-only", REGISTRATION_COMMIT, "rlt-kf-006/").splitlines()
early = [f for f in files if f.endswith(".lean") or "/independent/" in f or "/evidence/" in f]
row(files and not early, f"registration commit {REGISTRATION_COMMIT[:12]}: {len(files)} files, {len(early)} proofs, checks or evidence")
mark = "## Changes after registration"
then = git("show", f"{REGISTRATION_COMMIT}:rlt-kf-006/REGISTRATION.md")
now = (ROOT / "rlt-kf-006/REGISTRATION.md").read_text("utf-8")
row(mark in then and then.split(mark)[0] == now.split(mark)[0], "REGISTRATION.md unchanged above its change list")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

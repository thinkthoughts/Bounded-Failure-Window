"""Show that this branch only adds files under rlt-kf-001d-stochastic/: nothing at the thesis commit 99ff3d16 and nothing at the accepted
003 author-reading baseline d2e68b4b (proofs, registrations, sealed evidence) is modified, deleted or renamed. Also show
that the registration commit holds no Lean file and that REGISTRATION.md is unchanged above its change list since then.
Usage: python3 -I check_upstream.py     last line "RESULT PASS" iff all comparisons are clean"""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from targets import BASELINE_COMMIT, REGISTRATION_COMMIT, THESIS_COMMIT

git = lambda *a: subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, check=True).stdout
ok = True
for pin, allowed in ((THESIS_COMMIT, ("RLT-KF-001.md", "rlt-kf-001/", "rlt-kf-001c/", "rlt-kf-002/", "rlt-kf-003/",
                                      "rlt-kf-001d-stochastic/")),
                     (BASELINE_COMMIT, ("rlt-kf-001d-stochastic/",))):
    rows = [l.split("\t") for l in git("diff", "--no-renames", "--name-status", pin).splitlines()]
    bad = [r for r in rows if r[0] != "A" or not any(r[1] == a or (a.endswith("/") and r[1].startswith(a)) for a in allowed)]
    for r in bad:
        print("FAIL ", pin[:12], *r)
    print(f"{'PASS' if not bad else 'FAIL'}  against {pin[:12]}: {len(rows)} files added or changed, {len(bad)} outside {allowed}")
    ok &= not bad
files = git("ls-tree", "-r", "--name-only", REGISTRATION_COMMIT, "rlt-kf-001d-stochastic/").splitlines()
early = [f for f in files if f.endswith(".lean") or "/symbolic/" in f or "/evidence/" in f]
print(f"{'PASS' if files and not early else 'FAIL'}  registration commit {REGISTRATION_COMMIT[:12]}: {len(files)} files, "
      f"{len(early)} proofs, checks or evidence")
mark = "## Changes after registration"
then = git("show", f"{REGISTRATION_COMMIT}:rlt-kf-001d-stochastic/REGISTRATION.md")
now = (ROOT / "rlt-kf-001d-stochastic/REGISTRATION.md").read_text("utf-8")
same = mark in then and then.split(mark)[0] == now.split(mark)[0]
print(f"{'PASS' if same else 'FAIL'}  REGISTRATION.md unchanged above its change list")
ok &= bool(files) and not early and same
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

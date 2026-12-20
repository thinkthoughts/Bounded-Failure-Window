"""Show that this branch only adds 001C files: nothing upstream (99ff3d16) and nothing of the accepted 001A/B evidence
baseline (fe9c1f04) is modified, deleted or renamed.
Usage: python3 -I check_upstream.py     last line "RESULT PASS" iff both comparisons are clean"""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from targets import BASELINE_COMMIT, THESIS_COMMIT

git = lambda *a: subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, check=True).stdout
ok = True
for pin, allowed in ((THESIS_COMMIT, ("RLT-KF-001.md", "rlt-kf-001/", "rlt-kf-001c/")), (BASELINE_COMMIT, ("rlt-kf-001c/",))):
    rows = [l.split("\t") for l in git("diff", "--no-renames", "--name-status", pin).splitlines()]
    bad = [r for r in rows if r[0] != "A" or not any(r[1] == a or (a.endswith("/") and r[1].startswith(a)) for a in allowed)]
    for r in bad:
        print("FAIL ", pin[:12], *r)
    print(f"{'PASS' if not bad else 'FAIL'}  against {pin[:12]}: {len(rows)} files added or changed, {len(bad)} outside {allowed}")
    ok &= not bad
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

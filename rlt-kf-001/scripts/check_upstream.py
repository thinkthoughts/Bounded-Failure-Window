"""Show that this branch leaves every upstream file alone: against the pinned commit, only RLT files are added.
Usage: python3 -I check_upstream.py     last line "RESULT PASS" iff nothing upstream is modified, deleted or renamed"""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PIN = "99ff3d16c88d8a65b24cc32129a87c2230d97be3"
git = lambda *a: subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, check=True).stdout
rows = [l.split("\t") for l in git("diff", "--no-renames", "--name-status", PIN).splitlines()]
bad = [r for r in rows if r[0] != "A" or not (r[1] == "RLT-KF-001.md" or r[1].startswith("rlt-kf-001/"))]
for r in bad:
    print("FAIL ", *r)
print(f"{len(git('ls-tree', '-r', '--name-only', PIN).splitlines())} upstream files at {PIN[:12]}, {len(rows)} files added, {len(bad)} upstream files touched")
print("RESULT", "FAIL" if bad else "PASS")
sys.exit(1 if bad else 0)

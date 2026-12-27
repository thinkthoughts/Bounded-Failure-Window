"""The Lake manifest pins every downloaded package at the commit of the accepted 001A/B manifest, and adds only the accepted
001A/B, 001C, 001D, 003 and 004 packages of this repository, by path. Usage: python3 -I check_manifest.py"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
load = lambda p: {x["name"]: x for x in json.loads((ROOT / p).read_text("utf-8"))["packages"]}
a, c = load("rlt-kf-001/lean/lake-manifest.json"), load("rlt-kf-005/lean/lake-manifest.json")
local = {n: p["dir"] for n, p in c.items() if p["type"] == "path"}
ok = local == {"rltkf001": "../../rlt-kf-001/lean", "rltkf001c": "../../rlt-kf-001c/lean",
               "rltkf001d": "../../rlt-kf-001d-stochastic/lean", "rltkf003": "../../rlt-kf-003/lean",
               "rltkf004": "../../rlt-kf-004/lean"}
print(f"{'PASS' if ok else 'FAIL'}  accepted packages by path: {local}")
for name in sorted(set(a) | (set(c) - set(local))):
    same = name in a and name in c and a[name] == c[name]
    ok &= same
    print(f"{'PASS' if same else 'FAIL'}  {name} {c.get(name, {}).get('rev')}")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

"""The Lake manifest pins every package at the commit of the accepted 001A/B manifest and adds none.
Usage: python3 -I check_manifest.py"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
load = lambda p: {x["name"]: x for x in json.loads((ROOT / p).read_text("utf-8"))["packages"]}
a, c = load("rlt-kf-001/lean/lake-manifest.json"), load("rlt-kf-003/lean/lake-manifest.json")
ok = set(a) == set(c)
for name in sorted(set(a) | set(c)):
    same = name in a and name in c and a[name] == c[name]
    ok &= same
    print(f"{'PASS' if same else 'FAIL'}  {name} {c.get(name, {}).get('rev')}")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

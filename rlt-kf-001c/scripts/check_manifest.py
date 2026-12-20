"""The 001C Lake manifest pins every shared package at the commit of the accepted 001A/B manifest, and adds only the
path dependency on rlt-kf-001/lean. Usage: python3 -I check_manifest.py"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
load = lambda p: {x["name"]: x for x in json.loads((ROOT / p).read_text("utf-8"))["packages"]}
a, c = load("rlt-kf-001/lean/lake-manifest.json"), load("rlt-kf-001c/lean/lake-manifest.json")
ok = set(c) - set(a) == {"rltkf001"} and c["rltkf001"].get("type") == "path" and set(a) <= set(c)
for name in sorted(a):
    same = c.get(name, {}).get("rev") == a[name].get("rev")
    ok &= same
    print(f"{'PASS' if same else 'FAIL'}  {name} {a[name].get('rev')}")
print(f"{'PASS' if ok else 'FAIL'}  only addition: rltkf001 -> {c.get('rltkf001', {}).get('dir')}")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

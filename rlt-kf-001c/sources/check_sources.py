"""RLT-KF-001C: hold the registered passages (thesis and upstream scripts) to the files at the pinned commit.
A digest is the SHA-256 of the exact lines (UTF-8, LF). The 001A/B register is checked by its own script.
Usage: python3 -I check_sources.py      exit 0 and a last line "RESULT PASS" iff everything matches"""
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sha = lambda b: hashlib.sha256(b).hexdigest()
reg = json.loads((HERE / "sources.json").read_text("utf-8"))
ok = True
for f in reg["files"]:
    got = sha((ROOT / f["path"]).read_bytes())
    ok &= got == f["sha256"]
    print(f"{'PASS' if got == f['sha256'] else 'FAIL'}  {f['path']} sha256 {got}")
for p in reg["passages"]:
    a, b = p["lines"]
    chunk = b"".join((ROOT / p["file"]).read_bytes().splitlines(keepends=True)[a - 1:b])
    good = sha(chunk) == p["sha256"] and p["contains"] in chunk.decode("utf-8")
    ok &= good
    print(f"{'PASS' if good else 'FAIL'}  {p['id']} {p['file']}:{a}-{b}  {p['what']}")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

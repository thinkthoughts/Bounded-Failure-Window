"""RLT-KF-001A: hold the registered source passages to the thesis at the pinned commit.

Each passage is a line range of one file. The digest is the SHA-256 of those exact lines (UTF-8, LF).
Usage: python3 -I check_sources.py [--file THESIS.md]     exit 0 and a last line "RESULT PASS" iff everything matches
"""
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sha = lambda b: hashlib.sha256(b).hexdigest()


def main():
    reg = json.loads((HERE / "sources.json").read_text("utf-8"))
    path = Path(sys.argv[2]) if sys.argv[1:2] == ["--file"] else HERE.parents[1] / reg["file"]["path"]
    data = path.read_bytes()
    ok = sha(data) == reg["file"]["sha256"]
    print(f"{'PASS' if ok else 'FAIL'}  {reg['file']['path']} sha256 {sha(data)}")
    lines = data.splitlines(keepends=True)
    for p in reg["passages"]:
        a, b = p["lines"]
        chunk = b"".join(lines[a - 1:b])
        good = sha(chunk) == p["sha256"] and p["contains"] in chunk.decode("utf-8")
        ok &= good
        print(f"{'PASS' if good else 'FAIL'}  {p['id']} lines {a}-{b} sha256 {sha(chunk)}  {p['what']}")
    print("RESULT", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

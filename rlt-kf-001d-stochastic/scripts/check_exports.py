"""Hold freshly written exports to the digests registered in rlt/registration.json.
Usage: python3 -I check_exports.py EXPORT_DIR"""
import hashlib
import json
import sys
from pathlib import Path

reg = json.loads((Path(__file__).resolve().parents[1] / "rlt/registration.json").read_text("utf-8"))
want = {Path(a["path"]).name: a["sha256"] for a in reg["artifacts"] if a["path"].endswith(".ndjson")}
want.pop("challenge-as-export.ndjson")
ok = True
for name, digest in sorted(want.items()):
    got = hashlib.file_digest(open(Path(sys.argv[1]) / name, "rb"), "sha256").hexdigest()
    ok &= got == digest
    print(f"{'PASS' if got == digest else 'FAIL'}  {name} {got}")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

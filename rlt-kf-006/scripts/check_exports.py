"""Hold freshly written exports to the digests registered in rlt/registration.json. Runs on Python 3.10 and later.
Usage: python3 -I check_exports.py EXPORT_DIR
Last line "RESULT PASS", exit 0, iff the register names exactly the four exports of targets.py, each once and with a well-formed
SHA-256, and each file has its registered digest. Else "RESULT FAIL", exit 1."""
import hashlib
import json
import re
import sys
from pathlib import Path

BLOCK = 1 << 20
ALIAS = "challenge-as-export.ndjson"        # the bytes of challenge.ndjson under a second role; no file of its own


def stream_sha256(path):
    """SHA-256 of a file, read in blocks. hashlib.file_digest would need Python 3.11 (finding KF-001D-F01)."""
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while block := fh.read(BLOCK):
            h.update(block)
    return h.hexdigest()


def main(export_dir):
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from targets import EXPORTS
    reg = json.loads((Path(__file__).resolve().parents[1] / "rlt/registration.json").read_text("utf-8"))
    rows = [(Path(a["path"]).name, a["sha256"]) for a in reg["artifacts"] if a["path"].endswith(".ndjson")]
    rows = sorted((r for r in rows if r[0] != ALIAS), key=lambda r: r[0])
    ok = [n for n, _ in rows] == sorted(EXPORTS)
    if not ok:
        print(f"FAIL  the register names {[n for n, _ in rows]}, expected {sorted(EXPORTS)}")
    for name, digest in rows:
        path = Path(export_dir) / name
        if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
            good, note = False, f"malformed registered digest {digest!r}"
        elif not path.is_file():
            good, note = False, "missing export"
        else:
            note = stream_sha256(path)
            good = note == digest
        ok &= good
        print(f"{'PASS' if good else 'FAIL'}  {name} {note}")
    print("RESULT", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))

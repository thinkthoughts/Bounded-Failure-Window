"""Statement-closure digests of the RLT-KF-002 targets, read from the challenge export by RLT's own reader.
A digest covers a statement and every definition it rests on, and no proof.
Usage: PYTHON_OF_RLT_SDK rlt/statement_digests.py EXPORT_DIR [--check]
Without --check it writes rlt/statement-digests.json; with it, it compares and exits 1 on a difference."""
import json
import sys
from pathlib import Path

from rlt_rv.backends.lean_export import read

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from targets import TARGETS

exp = read(str(Path(sys.argv[1]) / "challenge.ndjson"))
doc = {"format": "rlt-kf-002/statement-digests/1", "from": "lean/ChallengeT.lean",
       "digests": {t: exp.statement_closure_sha256(t)[0] for t in TARGETS}}
out = HERE / "statement-digests.json"
if "--check" in sys.argv:
    same = json.loads(out.read_text("utf-8")) == doc
    print("RESULT", "PASS" if same else "FAIL")
    sys.exit(0 if same else 1)
out.write_text(json.dumps(doc, indent=1) + "\n")
print(f"wrote {len(TARGETS)} digests")

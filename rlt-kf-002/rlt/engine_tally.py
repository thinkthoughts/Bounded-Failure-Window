"""Count what each engine said about every record of the two compared exports, keeping apart verified, rejected, unsupported,
execution error and disagreement. An unsupported record or an engine error is not a rejection, and neither is a pass.
Usage: python3 -I rlt/engine_tally.py WORKSPACE_DIR OUT.json     (WORKSPACE_DIR as written by run_workspace.py)"""
import json
import sys
from collections import Counter
from pathlib import Path

runs = Path(sys.argv[1]) / "ws/evidence/run-0001"
out, ok = {}, True
for ob in ("MV-ENGINES", "NC-ENGINES"):
    doc = json.loads((runs / ob / "native.json").read_text("utf-8"))["document"]
    ox = Counter(d["verdict"] for d in json.loads((runs / ob / "raw/engine-1.stdout").read_text("utf-8"))["decls"])
    nn = Counter(json.loads(l)["verdict"] for l in (runs / ob / "raw/engine-2.stdout").read_text("utf-8").splitlines()
                 if l.startswith('{"name"'))
    out[ob] = {"records": doc["export"]["records"], "classes": doc["export_replay_classes"], "oxilean": ox, "nanoda": nn,
               "engine_status": {e["engine"]: e["status"] for e in doc["engines"]}}
    good = set(ox) == set(nn) == {"verified"} and doc["export_replay_classes"] == {"agree_pass": doc["export"]["records"]}
    ok &= good
    print(f"{'PASS' if good else 'FAIL'}  {ob}: {doc['export']['records']} records; oxilean {dict(ox)}; nanoda {dict(nn)}; "
          f"classes {doc['export_replay_classes']}")
Path(sys.argv[2]).write_text(json.dumps(out, indent=1) + "\n")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

"""Run the RLT-KF-001C research workspace (rlt_sdk.workspace) and replay its package.

Usage: PYTHON_OF_RLT_SDK rlt/run_workspace.py EXPORT_DIR WORK_DIR
Needs RLT_SDK_OXILEAN_VERIFY and RLT_SDK_NANODA_PERDECL. WORK_DIR must not exist.
Writes WORK_DIR/{ws,review,ws.zip,replay.json}. Exit 0 iff satisfied and reproduced.
"""
import json
import shutil
import sys
from pathlib import Path

from rlt_sdk.workspace import Workspace, export, replay

HERE = Path(__file__).resolve().parent
KF = HERE.parent
ROOT = KF.parent
EXP, WORK = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
WORK.mkdir(parents=True)
LOCAL = {"inputs/lean/challenge-as-export.ndjson": EXP / "challenge.ndjson",
         "inputs/source/Thesis_Draft_full.md": ROOT / "thesis/Thesis_Draft_full.md",
         "inputs/source/sources.json": KF / "sources/sources.json",
         "inputs/source/REGISTRATION.md": KF / "REGISTRATION.md",
         "inputs/lean/Envelope.lean": KF / "lean/RltKf001C/Envelope.lean",
         "inputs/lean/NormalForm.lean": ROOT / "rlt-kf-001/lean/RltKf001/NormalForm.lean",
         "inputs/lean/ChallengeC.lean": KF / "lean/ChallengeC.lean",
         "inputs/lean/lake-manifest.json": KF / "lean/lake-manifest.json"}
for a in json.loads((HERE / "registration.json").read_text("utf-8"))["artifacts"]:
    dst = WORK / "materials" / a["path"]
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(LOCAL.get(a["path"], EXP / Path(a["path"]).name), dst)

ws = Workspace.register(str(HERE / "registration.json"), str(WORK / "ws"))
ws.acquire(str(WORK / "materials"))
ws.execute(allow_exec=True)
ws.reconcile()
manifest = ws.freeze()
ws.report()
export(ws, str(WORK / "ws.zip"))
rep = replay(str(WORK / "ws.zip"), str(WORK / "review"), allow_exec=True, expect_manifest=manifest)
report = json.loads((WORK / "ws/reports/report.json").read_text("utf-8"))
(WORK / "replay.json").write_text(json.dumps(rep, indent=1, sort_keys=True, default=str) + "\n")
overall = report.get("overall") or report.get("status")
print("manifest", manifest)
print("workspace", json.dumps(overall))
print("replay", rep["status"])
good = "OBLIGATIONS_SATISFIED" in json.dumps(overall) and rep["status"] == "REPRODUCED"
print("RESULT", "PASS" if good else "FAIL")
sys.exit(0 if good else 1)

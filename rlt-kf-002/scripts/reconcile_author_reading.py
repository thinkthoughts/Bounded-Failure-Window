"""Reconcile the recipient-relayed 002 author reading on the original VPS.
Run with the installed SDK Python from a clean publication worktree.
No Lean build, export regeneration, upstream changes or push.
"""
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile

PIN = "9292324dcc1c9cbdf42241bf0fadca625a6b3a94"
MANIFEST = "b6f81815587cd81b999b1f3610ba4003e1e91c8577a3deb918764ab05c586f7f"
KF = Path(__file__).resolve().parents[1]
W = Path(sys.argv[1]).resolve()
SRC = W / "src"
A = KF / "evidence/vps-acceptance"
DEST = KF / "evidence/author-reconciliation"
REVIEWER = "john-holder-author-reading-relayed-by-dan"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def require(ok, msg):
    if not ok:
        raise SystemExit(msg)

def run(args, **kw):
    return subprocess.run([str(x) for x in args], check=True, **kw)

def git(path, *args):
    return run(["git", "-C", path, *args], capture_output=True, text=True).stdout.strip()

require(git(SRC, "rev-parse", "HEAD") == PIN, "Original replay source pin differs")
require(not git(KF.parent, "status", "--porcelain"), "Publication checkout must be clean")
require(not git(SRC, "status", "--porcelain"), "Replay source must be clean")
require(not DEST.exists(), "Reconciliation already exists")
require(sha(A / "SHA256SUMS") == MANIFEST, "VPS manifest differs")
run(["sha256sum", "--strict", "-c", "SHA256SUMS"], cwd=A)
require(sha(W / "run/summary.json") == sha(A / "run/summary.json"), "Local replay summary differs")
summary = json.loads((A / "run/summary.json").read_text())
require(summary["overall"] == "PASS" and summary["scope"] == "full" and summary["commit"] == PIN
        and summary["working_tree_changes"] == [] and len(summary["steps"]) == 32
        and all(x["outcome"] == "PASS" and x["exit"] == 0 for x in summary["steps"]), "Not the registered 32-stage PASS")
keys = ["RLT_SDK_PYTHON", "RLT_SDK_OXILEAN_VERIFY", "RLT_SDK_NANODA_PERDECL"]
for key, line in zip(keys, (A / "backend-sha256.txt").read_text().splitlines(), strict=True):
    require(sha(Path(os.environ[key])) == line.split()[0], "Backend fingerprint mismatch: " + key)
require(Path(sys.executable).absolute() == Path(os.environ["RLT_SDK_PYTHON"]).absolute(), "Use SDK Python")
require(sha(W / "run/exports/solution.ndjson") == sha(W / "run/rv/stage/solution.ndjson"), "Replay export differs from original RV stage")

with tempfile.TemporaryDirectory(prefix="kf002-author-rv-", dir=W) as td:
    tmp = Path(td)
    out = tmp / "evidence"
    out.mkdir()
    shutil.copyfile(KF / "AUTHOR_READING.md", out / "author-reading.md")
    claim = {"schema": "rlt-rv/compliance/v1", "claims": [
        {"requirement": "K2-R09", "status": "PASS", "basis": "READ",
         "evidence": ["evidence/author-reading.md"],
         "notes": "Author response relayed by Dan Hawkley; not a direct author submission."}]}
    compliance = out / "author-compliance.json"
    compliance.write_text(json.dumps(claim, indent=2) + "\n")
    zpath = out / "author-reading-submission.zip"
    files = {"compliance.json": compliance.read_bytes(), "evidence/author-reading.md": (out / "author-reading.md").read_bytes()}
    files["SHA256SUMS"] = "".join(f"{hashlib.sha256(v).hexdigest()}  {k}\n" for k,v in sorted(files.items())).encode()
    with zipfile.ZipFile(zpath, "w", zipfile.ZIP_DEFLATED) as z:
        for k,v in sorted(files.items()):
            z.writestr(zipfile.ZipInfo(k, (2026,12,22,0,0,0)),v)
    work = tmp / "fresh"
    print("Rerunning registered RV baseline using existing exports...", flush=True)
    with (out / "baseline-rerun.log").open("w") as log:
        run([sys.executable, SRC / "rlt-kf-002/rlt/run_rv.py", W / "run/exports", work], stdout=log, stderr=subprocess.STDOUT)
    ws = work / "rv"
    print("Importing author reading and reconciling...", flush=True)
    with (out / "reconcile.log").open("w") as log:
        for args in [["import","submission",zpath,"--reviewer",REVIEWER],["validate"],["reconcile","--allow-exec"],["report"]]:
            run([sys.executable,"-m","rlt_rv","-w",ws,*args],stdout=log,stderr=subprocess.STDOUT)
    for name in ("matrix.tsv","matrix.md","reconciliation.json","assessment.md","assessment.json"):
        shutil.copyfile(ws / "reports" / name,out / name)
    shutil.copyfile(ws / "independent/results.json",out / "independent-results.json")
    with (out / "matrix.tsv").open() as f:
        rows = {r["requirement"]:r for r in csv.DictReader(f,delimiter="\t")}
    require(set(rows) == {f"K2-R{i:02d}" for i in range(1,12)}, "Unexpected requirement set")
    require(all(rows[f"K2-R{i:02d}"]["consolidated"] == "VERIFIED_PASS" for i in range(1,9)), "Machine checks did not reproduce")
    require(rows["K2-R09"]["consolidated"] == "CLAIMED_PASS" and rows["K2-R09"]["claim:"+REVIEWER] == "PASS" and rows["K2-R09"]["claim:kf-002-implementer"] == "PASS", "Author reading not registered")
    require(all(rows[k]["consolidated"] == "UNRESOLVED" for k in ("K2-R10","K2-R11")), "Unexpected optional verdict")
    doc = json.loads((out / "reconciliation.json").read_text())
    require("INCOMPLETE" in json.dumps(doc["overall"]), "Unexpected machine status")
    (out / "SHA256SUMS").write_text("".join(f"{sha(p)}  {p.name}\n" for p in sorted(out.iterdir())))
    run(["sha256sum","--strict","-c","SHA256SUMS"],cwd=out)
    shutil.copytree(out,DEST)

print((DEST / "matrix.tsv").read_text())
print("AUTHOR RECONCILIATION PREPARED; inspect for private information before commit/push.")

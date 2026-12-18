"""Prepare the RLT-KF-001 VPS acceptance publication, without committing or pushing.

Run from a clean publication worktree using the original replay directory as the argument.
The existing sealed evidence is copied unchanged. No Lean build or export regeneration is needed.
The author record is a recipient-relayed summary, not a signature or machine semantic check.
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

PIN = "75b4136c08e565343364a354ffa516c11ab36846"
MANIFEST = "7ff04425b8144060207795d7d3dd1e80b8cc804b122c9c59944c339b321b2c6b"
KF = Path(__file__).resolve().parents[1]
ROOT = KF.parent
D = Path(sys.argv[1]).resolve()
SRC = D / "source"
A = D / "evidence-acceptance"
DEST = KF / "evidence" / "vps-acceptance"
RECON = KF / "evidence" / "author-reconciliation"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def run(args, **kw):
    return subprocess.run([str(x) for x in args], check=True, **kw)

require(run(["git", "-C", SRC, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip() == PIN,
        "Original replay source pin differs")
require(not run(["git", "-C", ROOT, "status", "--porcelain"], capture_output=True, text=True).stdout.strip(),
        "Publication checkout is not clean")
require(not DEST.exists() and not RECON.exists(), "Publication directories already exist")
require(sha(A / "SHA256SUMS") == MANIFEST, "Original manifest digest differs")
run(["sha256sum", "--strict", "-c", "SHA256SUMS"], cwd=A)
expected = {"core-summary.json", "sdk-replay.json", "sdk-report.json", "18-statement-digests.log",
            "19-rlt-workspace.log", "20-rlt-rv.log", "backend-sha256.txt", "environment.txt",
            "source-commit.txt", "timestamp-utc.txt", "rv-matrix.tsv", "SHA256SUMS"}
require({p.name for p in A.iterdir()} == expected and all(p.is_file() and not p.is_symlink() for p in A.iterdir()),
        "Unexpected file set in sealed evidence")
require((A / "source-commit.txt").read_text().strip() == PIN, "Sealed source pin differs")
summary = json.loads((A / "core-summary.json").read_text())
require(summary["overall"] == "PASS" and summary["scope"] == "core" and summary["commit"] == PIN
        and summary["working_tree_changes"] == [] and len(summary["steps"]) == 20
        and all(row["outcome"] == "PASS" and row["exit"] == 0 for row in summary["steps"]),
        "Core results differ from registered 20/20 PASS")
for name in ("18-statement-digests.log", "19-rlt-workspace.log", "20-rlt-rv.log"):
    require("RESULT PASS" in (A / name).read_text().splitlines(), name + " lacks RESULT PASS")

# Copy sealed evidence only; never upload exports, Lake caches or the SDK workspace.
shutil.copytree(A, DEST)
RECON.mkdir()
author = RECON / "author-reading.md"
author.write_text("""# KF-R08 — author reading

Author: John Holder. Response relayed by recipient Dan Hawkley, December 18, 2026.
Source: private email provided by Dan; this is a summary, not a verbatim publication,
direct author upload, cryptographic signature, or external authentication.

Reviewed bundle: implementation/evidence revision 75b4136c08e565343364a354ffa516c11ab36846.
Registered source: thesis manuscript at 99ff3d16c88d8a65b24cc32129a87c2230d97be3.
Requirement: KF-R08, correspondence of the formal statements to the registered passages.

Holder reviewed the bundle and author-response register and signed off on the author
reading. He accepted Proposition 3.1 as a premise for 001A, with its derivation to
be considered separately. He acknowledged the omitted gain convention, appreciated
the finding, and has prepared a scope sentence for the journal version. He accepted
the Markdown source (used to compile the PDF) as the registered text and checked
the fork copy against his own. He accepted MIT for the code and CC BY for the text.
He requested inspectable VPS run evidence and a report consistent with the 23/23
result rather than a developer-only report.

Scope: author acceptance of the registered algebra and correspondence, not independent
computational verification, stochastic derivation, physical validation, or venture
endorsement. The exact wording of the future journal scope sentence has not been supplied.
""", encoding="utf-8")
claim = {"schema": "rlt-rv/compliance/v1", "claims": [
    {"requirement": "KF-R08", "status": "PASS", "basis": "READ",
     "evidence": ["evidence/author-reading.md"],
     "notes": "Author response relayed by recipient Dan Hawkley; not a direct author submission."}]}
compliance = RECON / "author-compliance.json"
compliance.write_text(json.dumps(claim, indent=2) + "\n")
rpy = os.environ["RLT_SDK_PYTHON"]
with tempfile.TemporaryDirectory(prefix="kf-author-rv-", dir=D) as td:
    work = Path(td) / "fresh"
    with (RECON / "baseline-rerun.log").open("w") as log:
        run([rpy, SRC / "rlt-kf-001/rlt/run_rv.py", D / "evidence-core/exports", work],
            stdout=log, stderr=subprocess.STDOUT)
    zip_path = RECON / "author-reading-submission.zip"
    files = {"compliance.json": compliance.read_bytes(), "evidence/author-reading.md": author.read_bytes()}
    files["SHA256SUMS"] = "".join(f"{hashlib.sha256(v).hexdigest()}  {k}\n" for k, v in sorted(files.items())).encode()
    with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as z:
        for k, v in sorted(files.items()):
            z.writestr(zipfile.ZipInfo(k, (2026, 12, 18, 0, 0, 0)), v)
    ws = work / "rv"
    with (RECON / "reconcile.log").open("w") as log:
        for args in [
            ["import", "submission", zip_path, "--reviewer", "john-holder-author-reading-relayed-by-dan"],
            ["validate"], ["reconcile", "--allow-exec"], ["report"],
        ]:
            run([rpy, "-m", "rlt_rv", "-w", ws, *args], stdout=log, stderr=subprocess.STDOUT)
    for name in ("matrix.tsv", "matrix.md", "reconciliation.json", "assessment.md", "assessment.json"):
        shutil.copyfile(ws / "reports" / name, RECON / name)
    shutil.copyfile(ws / "independent/results.json", RECON / "independent-results.json")

with (RECON / "matrix.tsv").open() as f:
    rows = {r["requirement"]: r for r in csv.DictReader(f, delimiter="\t")}
require(set(rows) == {f"KF-R0{i}" for i in range(1, 10)}, "Unexpected requirement set")
require(all(rows[f"KF-R0{i}"]["consolidated"] == "VERIFIED_PASS" for i in range(1, 8)),
        "Machine checks did not reproduce")
require(rows["KF-R08"]["consolidated"] == "CLAIMED_PASS" and
        rows["KF-R08"]["claim:john-holder-author-reading-relayed-by-dan"] == "PASS",
        "Author reading not registered as expected")
require(rows["KF-R09"]["consolidated"] == "UNRESOLVED", "Unexpected stochastic verdict")
doc = json.loads((RECON / "reconciliation.json").read_text())
# The machine status remains incomplete: human reading cannot be converted to a semantic engine result.
require("INCOMPLETE" in json.dumps(doc["overall"]), "Unexpected overall verdict")

# Retain the original developer report at the replay commit; bring the branch's report up to date.
report = KF / "REPORT.md"
t = report.read_text()
def replace(old, new):
    global t
    require(old in t, "Report changed: " + old[:70])
    t = t.replace(old, new, 1)

replace("**Status.** Developer evidence from one cloud workspace. Independent reproduction and research acceptance are pending.",
        """**Status (18 December 2026).** Developer run retained at its original pin. Dan Hawkley independently reproduced all 23 registered computational stages on a separate VPS (20 core + 3 SDK/RV stages, two runs) from clean commit `75b4136c08e565343364a354ffa516c11ab36846`. The 11-file sealed acceptance manifest was checked before publication. John Holder signed off on the author reading; a recipient-relayed summary and separate RLT-RV submission record that response. RLT-RV remains machine-INCOMPLETE (7/8 mandatory VERIFIED_PASS; KF-R08 CLAIMED_PASS with both readings; optional KF-R09 UNRESOLVED).

- [Sealed VPS acceptance evidence](evidence/vps-acceptance/), including core summary, SDK logs, original RV matrix, backend hashes, environment and SHA256SUMS. Manifest SHA-256: `""" + MANIFEST + """`.
- [Author-reading record and reconciled matrix](evidence/author-reconciliation/). The reading is not a machine semantic check or a cryptographically signed author submission.
- The independent VPS operator used installed SDK dev3 backends; recorded binary fingerprints establish binary identity, not source-to-binary provenance. Developer export record counts below remain developer-run counts.""")
replace("Is G ≥ 0 the intended convention throughout chapter 3?",
        "Holder acknowledged the omitted gain convention and has prepared a scope sentence for the journal version; exact wording was not supplied.")
replace("| Source fidelity | reading, [`CORRESPONDENCE.md`](CORRESPONDENCE.md) | CLAIMED | open to a reviewer |",
        "| Source fidelity | reading, [`CORRESPONDENCE.md`](CORRESPONDENCE.md) and [author response](evidence/author-reconciliation/author-reading.md) | AUTHOR READING ACCEPTED; RV CLAIMED_PASS | human correspondence, not machine verification |")
replace("REPRODUCED. Same machine and operator, so this is a replay and no independent reproduction",
        "REPRODUCED on developer machine; independently reproduced as one stage of the VPS run")
replace("Overall **INCOMPLETE** until a reviewer assesses KF-R08",
        "Overall **INCOMPLETE** under current machine rules; KF-R08 now also has an author-reading PASS, not a semantic engine check")
replace("## Next\n\n1. Independent replay on the VPS, with the commands in [`README.md`](README.md).\n2. A reviewer's reading of `Challenge.lean` against chapter 3, for KF-R08.\n3. The author's answer on G ≥ 0.",
        "## Next\n\nVPS replay and author reading are complete for the algebraic scope. Share the pinned evidence; keep the stochastic derivation and physical correspondence separate. Backend source-to-binary provenance remains to be reconciled.")
replace("No person has yet reviewed the result.", "That describes the original developer run. Dan Hawkley subsequently operated the independent VPS replay; John Holder reviewed and accepted the author reading. ChatGPT prepared the publication and reconciliation procedure.")
report.write_text(t)
with (RECON / "SHA256SUMS").open("w") as f:
    for p in sorted(RECON.iterdir()):
        if p.name != "SHA256SUMS":
            f.write(f"{sha(p)}  {p.name}\n")
run(["sha256sum", "--strict", "-c", "SHA256SUMS"], cwd=RECON)
print((RECON / "matrix.tsv").read_text())
print("PUBLICATION PREPARED; inspect evidence for private information before git add/commit/push.")

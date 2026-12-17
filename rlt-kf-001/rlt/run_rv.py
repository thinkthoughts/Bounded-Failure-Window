"""Build and reconcile the RLT-RV workspace of RLT-KF-001B: one implementer submission, independent checks.

Usage: PYTHON_OF_RLT_SDK rlt/run_rv.py EXPORT_DIR WORK_DIR       needs RLT_SDK_OXILEAN_VERIFY; WORK_DIR must not exist
Expected: KF-R01 to KF-R07 VERIFIED_PASS, KF-R08 CLAIMED_PASS (a reading, open to a reviewer), KF-R09 UNRESOLVED
(claimed NOT_RUN). Statements are held to rlt/statement-digests.json. A challenge export cannot serve here: the backend
asks every challenge declaration that is no target to be identical, and each requirement names only some targets.
The overall status is therefore INCOMPLETE, and this program exits 0 exactly when the matrix is that one.
"""
import hashlib
import json
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path

from rlt_sdk.lean_backends import OxiLean

HERE = Path(__file__).resolve().parent
KF = HERE.parent
EXP, WORK = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
P = "RLT.KF001."
TARGETS = {"KF-R03": ["variance_den_pos", "V_den_pos", "excess_den_pos"], "KF-R04": ["normal_form"],
           "KF-R05": ["excess_identity"],
           "KF-R06": ["one_lt_V_iff", "floor_lt_variance_iff_q", "floor_lt_variance_iff_gain"],
           "KF-R07": ["V_zero", "V_two", "V_eq_one_iff"]}
EXPECT = {**{f"KF-R0{i}": "VERIFIED_PASS" for i in range(1, 8)}, "KF-R08": "CLAIMED_PASS", "KF-R09": "UNRESOLVED"}

stage = WORK / "stage"
stage.mkdir(parents=True)
for src in (EXP / "solution.ndjson", KF / "symbolic/partg_independent.py",
            KF.parent / "thesis/Thesis_Draft_full.md"):
    shutil.copyfile(src, stage / src.name)
thesis = json.loads((KF / "sources/sources.json").read_text("utf-8"))["file"]["sha256"]
digests = json.loads((HERE / "statement-digests.json").read_text("utf-8"))["digests"]
ox = OxiLean()
checks = {
    "KF-R01": [{"engine": "sha256", "label": "thesis text equals the registered digest",
                "file": "requirements/assets/Thesis_Draft_full.md", "expect": thesis}],
    "KF-R02": [{"engine": "command", "label": "exact quotient arithmetic, standard library only",
                "argv": ["{python}", "-I", "{assets}/partg_independent.py"], "timeout": 600, "expect_exit": 0,
                "expect_stdout": "^RESULT PASS$"}]}
for req, names in TARGETS.items():
    r = ox.request(stage / "solution.ndjson", [P + n for n in names], statement_digests=digests)
    r["export"]["path"] = "requirements/assets/solution.ndjson"
    checks[req] = [{"engine": "oxilean", "label": "export replay, statements held to the digests of Challenge.lean", "request": r}]
(stage / "checks.json").write_text(json.dumps(
    {"schema": "rlt-rv/checks/v1", "assets": ["solution.ndjson", "partg_independent.py", "Thesis_Draft_full.md"],
     "checks": checks}, indent=1) + "\n")

files = {"compliance.json": HERE / "compliance.json", "evidence/sources.json": KF / "sources/sources.json",
         "evidence/partg_independent.py": KF / "symbolic/partg_independent.py",
         "evidence/NormalForm.lean": KF / "lean/RltKf001/NormalForm.lean",
         "evidence/CORRESPONDENCE.md": KF / "CORRESPONDENCE.md"}
sums = "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {n}\n" for n, p in sorted(files.items()))
with zipfile.ZipFile(stage / "implementer.zip", "w") as z:
    for n, data in [*((n, p.read_bytes()) for n, p in sorted(files.items())), ("SHA256SUMS", sums.encode())]:
        z.writestr(zipfile.ZipInfo(n, (2026, 12, 17, 0, 0, 0)), data)


def rv(*a):
    cp = subprocess.run([sys.executable, "-m", "rlt_rv", *a], capture_output=True, text=True)
    print("$ rlt-rv", *(str(x).replace(str(WORK), "WORK") for x in a), f"-> exit {cp.returncode}")
    if cp.returncode:
        print(cp.stdout[-3000:], cp.stderr[-3000:])
    return cp.returncode


ws = str(WORK / "rv")
codes = [rv("init", ws, "--requirements", str(HERE / "requirements.json"), "--title", "RLT-KF-001B, exact algebra of the Normal Form"),
         rv("-w", ws, "import", "submission", str(stage / "implementer.zip"), "--reviewer", "kf-001b-implementer"),
         rv("-w", ws, "import", "checks", str(stage / "checks.json")),
         rv("-w", ws, "validate"), rv("-w", ws, "reconcile", "--allow-exec"), rv("-w", ws, "report")]
matrix = (WORK / "rv/reports/matrix.tsv").read_text("utf-8")
print(matrix)
rows = {l.split("\t")[0]: l for l in matrix.splitlines() if l.startswith("KF-")}
good = not any(codes) and set(rows) == set(EXPECT) and all(EXPECT[k] in rows[k].split("\t") for k in EXPECT)
print("RESULT", "PASS" if good else "FAIL")
sys.exit(0 if good else 1)

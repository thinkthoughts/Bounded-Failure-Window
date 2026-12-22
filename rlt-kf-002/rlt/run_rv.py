"""Build and reconcile the RLT-RV workspace of RLT-KF-002: one implementer submission, independent checks.

Usage: PYTHON_OF_RLT_SDK rlt/run_rv.py EXPORT_DIR WORK_DIR       needs RLT_SDK_OXILEAN_VERIFY; WORK_DIR must not exist
Expected: K2-R01 to K2-R08 VERIFIED_PASS, K2-R09 CLAIMED_PASS (a reading, open to a reviewer), K2-R10 and K2-R11
UNRESOLVED (claimed NOT_RUN). Statements are held to rlt/statement-digests.json. The overall status is therefore
INCOMPLETE, as in 001C, and this program exits 0 exactly when the matrix is that one.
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
ROOT = KF.parent
sys.path.insert(0, str(KF / "scripts"))
from targets import PREFIX, ROWS

EXP, WORK = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
GROUPS = {"K2-R03": ("KT-Q", "KT-R"), "K2-R04": ("KT-M", "KT-U", "KT-P"), "K2-R05": ("KT-S",), "K2-R06": ("KT-A",),
          "K2-R07": ("KT-W", "KT-E"), "K2-R08": ("KT-X",)}
TARGETS = {req: [PREFIX + n for row, names in ROWS.items() if row.startswith(p) for n in names] for req, p in GROUPS.items()}
assert sum(map(len, TARGETS.values())) == sum(map(len, ROWS.values()))
EXPECT = {**{f"K2-R0{i}": "VERIFIED_PASS" for i in range(1, 9)}, "K2-R09": "CLAIMED_PASS",
          "K2-R10": "UNRESOLVED", "K2-R11": "UNRESOLVED"}

stage = WORK / "stage"
stage.mkdir(parents=True)
for src in (EXP / "solution.ndjson", KF / "symbolic/matched_variance_independent.py",
            ROOT / "thesis/Thesis_Draft_full.md"):
    shutil.copyfile(src, stage / src.name)
thesis = json.loads((KF / "sources/sources.json").read_text("utf-8"))["files"][0]["sha256"]
digests = json.loads((HERE / "statement-digests.json").read_text("utf-8"))["digests"]
ox = OxiLean()
checks = {
    "K2-R01": [{"engine": "sha256", "label": "thesis text equals the registered digest",
                "file": "requirements/assets/Thesis_Draft_full.md", "expect": thesis}],
    "K2-R02": [{"engine": "command", "label": "exact and high-precision arithmetic, standard library only",
                "argv": ["{python}", "-I", "{assets}/matched_variance_independent.py"], "timeout": 600, "expect_exit": 0,
                "expect_stdout": "^RESULT PASS$"}]}
for req, names in TARGETS.items():
    r = ox.request(stage / "solution.ndjson", names, statement_digests={n: digests[n] for n in names})
    r["export"]["path"] = "requirements/assets/solution.ndjson"
    checks[req] = [{"engine": "oxilean", "label": "export replay, statements held to the digests of ChallengeT.lean", "request": r}]
assets = ["solution.ndjson", "matched_variance_independent.py", "Thesis_Draft_full.md"]
(stage / "checks.json").write_text(json.dumps({"schema": "rlt-rv/checks/v1", "assets": assets, "checks": checks}, indent=1) + "\n")

files = {"compliance.json": HERE / "compliance.json", "evidence/sources.json": KF / "sources/sources.json",
         "evidence/matched_variance_independent.py": KF / "symbolic/matched_variance_independent.py",
         "evidence/MatchedVariance.lean": KF / "lean/RltKf002/MatchedVariance.lean",
         "evidence/REGISTRATION.md": KF / "REGISTRATION.md",
         "evidence/CORRESPONDENCE.md": KF / "CORRESPONDENCE.md"}
sums = "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {n}\n" for n, p in sorted(files.items()))
with zipfile.ZipFile(stage / "implementer.zip", "w") as z:
    for n, data in [*((n, p.read_bytes()) for n, p in sorted(files.items())), ("SHA256SUMS", sums.encode())]:
        z.writestr(zipfile.ZipInfo(n, (2026, 12, 22, 0, 0, 0)), data)


def rv(*a):
    cp = subprocess.run([sys.executable, "-m", "rlt_rv", *a], capture_output=True, text=True)
    print("$ rlt-rv", *(str(x).replace(str(WORK), "WORK") for x in a), f"-> exit {cp.returncode}")
    if cp.returncode:
        print(cp.stdout[-3000:], cp.stderr[-3000:])
    return cp.returncode


ws = str(WORK / "rv")
codes = [rv("init", ws, "--requirements", str(HERE / "requirements.json"),
            "--title", "RLT-KF-002, correlation time at matched variance"),
         rv("-w", ws, "import", "submission", str(stage / "implementer.zip"), "--reviewer", "kf-002-implementer"),
         rv("-w", ws, "import", "checks", str(stage / "checks.json")),
         rv("-w", ws, "validate"), rv("-w", ws, "reconcile", "--allow-exec"), rv("-w", ws, "report")]
matrix = (WORK / "rv/reports/matrix.tsv").read_text("utf-8")
print(matrix)
rows = {l.split("\t")[0]: l for l in matrix.splitlines() if l.startswith("K2-")}
good = not any(codes) and set(rows) == set(EXPECT) and all(EXPECT[k] in rows[k].split("\t") for k in EXPECT)
print("RESULT", "PASS" if good else "FAIL")
sys.exit(0 if good else 1)

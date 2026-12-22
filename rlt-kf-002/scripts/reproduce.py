"""RLT-KF-002: reproduce every step from a clean clone and write one log per step.

Usage (from anywhere):  python3 rlt-kf-002/scripts/reproduce.py OUT_DIR [--core]
Needs: git, uv (or PYTHON_T14 = an interpreter with rlt-kf-001/symbolic/requirements.txt installed), and elan on PATH.
--core leaves out the RLT steps. Without it they need RLT_SDK_PYTHON (the interpreter of an installed rlt-sdk
0.1.0.dev3), RLT_SDK_OXILEAN_VERIFY and RLT_SDK_NANODA_PERDECL.

Step outcomes: PASS, FAIL, TIMEOUT, KILLED (ended by a signal, e.g. out of memory: no verdict), NOT_RUN. Overall: FAIL if a step failed; INCONCLUSIVE if one timed out, was
killed or did not run; else PASS. With --core the overall line names the smaller scope. Exit status 0, 1 or 3.
"""
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

KT = Path(__file__).resolve().parents[1]
ROOT = KT.parent
KF = ROOT / "rlt-kf-001"
LEAN = KT / "lean"
sys.path.insert(0, str(KT / "scripts"))
from targets import LEAN_TOOLCHAIN, THESIS_COMMIT, TARGETS

args = [a for a in sys.argv[1:] if not a.startswith("--")]
CORE = "--core" in sys.argv
if len(args) != 1:
    sys.exit(__doc__)
OUT = Path(args[0]).resolve()
OUT.mkdir(parents=True)
LOGS = OUT / "logs"
LOGS.mkdir()
EXPORTS = OUT / "exports"
sha = lambda b: hashlib.sha256(b).hexdigest()
steps = []


def step(name, argv, cwd=ROOT, timeout=3600, expect=None, env=None, skip=None):
    """Run one command. PASS needs exit 0 and, when given, every regular expression of `expect` in the output."""
    shown = " ".join(str(a) for a in argv).replace(str(OUT), "OUT").replace(str(ROOT), "REPO")
    row = {"step": name, "command": shown, "cwd": str(cwd).replace(str(OUT), "OUT").replace(str(ROOT), "REPO")}
    t0 = time.time()
    if skip:
        row.update(outcome="NOT_RUN", reason=skip)
    else:
        try:
            cp = subprocess.run([str(a) for a in argv], cwd=cwd, capture_output=True, timeout=timeout,
                                env={**os.environ, **(env or {})})
            text = (cp.stdout + cp.stderr).decode("utf-8", "replace")
            missing = [e for e in expect or [] if not re.search(e, text, re.M)]
            row.update(outcome="PASS" if cp.returncode == 0 and not missing else "FAIL", exit=cp.returncode)
            if cp.returncode < 0 or cp.returncode == 137:      # ended by a signal, e.g. out of memory: no verdict
                row["outcome"] = "KILLED"
            if missing:
                row["expected_text_missing"] = missing
            (LOGS / f"{name}.stdout.txt").write_bytes(cp.stdout)
            (LOGS / f"{name}.stderr.txt").write_bytes(cp.stderr)
            row.update(stdout_sha256=sha(cp.stdout), stderr_sha256=sha(cp.stderr))
        except subprocess.TimeoutExpired:
            row.update(outcome="TIMEOUT", timeout_seconds=timeout)
        except FileNotFoundError as e:
            row.update(outcome="NOT_RUN", reason=f"command not found: {e.filename}")
    row["seconds"] = round(time.time() - t0, 1)
    steps.append(row)
    print(f"{row['outcome']:8s} {name} ({row['seconds']} s)", flush=True)
    return row["outcome"] == "PASS"


PY = sys.executable
# Registration, sources and files
step("01-branch-and-baseline", [PY, "-I", KT / "scripts/check_upstream.py"], expect=[r"^RESULT PASS$"])
step("02-sources", [PY, "-I", KT / "sources/check_sources.py"], expect=[r"^RESULT PASS$"])
step("03-independent-check", [PY, "-I", KT / "symbolic/matched_variance_independent.py"], expect=[r"^RESULT PASS$"])

# Upstream Task 10 (T10.1, T10.6 and its diagnosis) and Task 13 (C2 rows 15, 16) in a scratch clone at the thesis commit.
# The recorded results are removed first: the Task 13 script returns an existing row file without recomputing it.
py = os.environ.get("PYTHON_T14")
if not py:
    venv = OUT / "venv-upstream"
    step("04a-venv", ["uv", "venv", "-q", "--python", "3.13", venv])
    step("04b-packages", ["uv", "pip", "install", "-q", "--python", venv / "bin/python", "-r", KF / "symbolic/requirements.txt"])
    py = venv / "bin/python"
scratch = OUT / "upstream"
C = scratch / "classification"
step("04c-scratch-clone", ["git", "clone", "-q", "--no-local", ROOT, scratch])
step("04d-scratch-checkout", ["git", "-c", "advice.detachedHead=false", "checkout", "-q", THESIS_COMMIT], cwd=scratch)
step("04e-remove-recorded-results", ["rm", "t10/results/t10_1.json", "t10/results/t10_6.json", "t10/results/t10_6_diag.json",
                                     "t13/results/c2_rows/row_15.json", "t13/results/c2_rows/row_16.json"], cwd=C)
step("05a-task10-symbolic", [py, "t10_symbolic.py"], cwd=C / "t10",
     expect=[r"^T10\.1: FAIL \(24/26\)$", r"\[PASS\].*tau_- tau_\+ - 1/lam\^2 == 0", r"\[PASS\].*rationalized P satisfies"])
step("05b-task10-tau", [py, "t10_tau.py"], cwd=C / "t10", timeout=7200,
     expect=[r"^T10\.6: FAIL \{'routes': True, 'shape': False, 'classes': True, 'relay': True, 'mc': True, 'regression': True\}$"])
step("05c-task10-tau-diagnosis", [py, "t10_tau_diag.py"], cwd=C / "t10", expect=[r"criterion error"])
step("05d-task13-rows-15-16", [py, "t13_audit_classes.py", "1000", "15", "16"], cwd=C / "t13", timeout=7200,
     expect=[r"^row 15 .*PASS", r"^row 16 .*PASS"])
step("05e-upstream-compared", [PY, "-I", KT / "scripts/compare_upstream.py", scratch], expect=[r"^RESULT PASS$"])

# Lean
step("06-lean-version", ["lake", "env", "lean", "--version"], cwd=LEAN,
     expect=[re.escape(LEAN_TOOLCHAIN.split(":v")[1]) + r".*8ace68f13a4e75a6379035dc8cb6366221ca8c1d"])
step("07-mathlib-cache", ["lake", "exe", "cache", "get"], cwd=LEAN)
step("08a-manifest-unchanged", ["git", "diff", "--exit-code", "--", "rlt-kf-002/lean/lake-manifest.json"])
step("08b-manifest-matches-001b", [PY, "-I", KT / "scripts/check_manifest.py"], expect=[r"^RESULT PASS$"])
step("09-lean-build", ["lake", "build", "RltKf002"], cwd=LEAN,
     expect=[r"AUDIT PASS: 127 constants, 90 theorems, permitted axioms only", r"^Build completed successfully"])
std = r" depends on axioms: \[propext, Classical\.choice, Quot\.sound\]"
step("10-print-axioms", ["lake", "env", "lean", "../controls/PrintAxioms.lean"], cwd=LEAN,
     expect=[rf"'RLT\.KF002\.{t}'{std}" for t in ("existsUnique_errP", "tendsto_ratio_atTop", "failureSet_eq_Ioo", "not_never_window")])
step("11-failing-scripts", [PY, "-I", KT / "scripts/run_controls.py"], cwd=LEAN, expect=[r"^RESULT PASS$"])
prefix = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=LEAN, capture_output=True, text=True).stdout.strip() \
    if shutil.which("lake") else ""
# One module at a time: together they need about 3.7 GiB, singly 2.9 GiB.
step("12a-leanchecker-proofs", ["lake", "env", f"{prefix}/bin/leanchecker", "RltKf002.MatchedVariance"], cwd=LEAN)
step("12b-leanchecker-controls", ["lake", "env", f"{prefix}/bin/leanchecker", "RltKf002.NegativeControls"], cwd=LEAN)
step("13-challenge-build", ["lake", "build", "ChallengeT", "ChallengeTWrong"], cwd=LEAN,
     expect=[r"declaration uses `sorry`", r"^Build completed successfully"])
step("14a-challenge-generated", [PY, "-I", KT / "scripts/make_challenge.py"], expect=[rf"wrote ChallengeT\.lean with {len(TARGETS)} statements"])
step("14b-challenge-unchanged", ["git", "diff", "--exit-code", "--", "rlt-kf-002/lean"])
step("15-exports", [PY, KT / "scripts/export.py", EXPORTS], cwd=LEAN)
step("16-exports-registered", [PY, "-I", KT / "scripts/check_exports.py", EXPORTS], expect=[r"^RESULT PASS$"])

# RLT SDK and RLT-RV
if not CORE:
    need = ("RLT_SDK_PYTHON", "RLT_SDK_OXILEAN_VERIFY", "RLT_SDK_NANODA_PERDECL")
    absent = [v for v in need if not os.environ.get(v)]
    why = f"not set: {', '.join(absent)}" if absent else None
    rpy = os.environ.get("RLT_SDK_PYTHON", "python3")
    step("17-backends", [rpy, KT / "rlt/record_backends.py", OUT / "backends.json"], skip=why, expect=[r"^RESULT PASS$"])
    step("18-statement-digests", [rpy, KT / "rlt/statement_digests.py", EXPORTS, "--check"], skip=why, expect=[r"^RESULT PASS$"])
    step("19-rlt-workspace", [rpy, KT / "rlt/run_workspace.py", EXPORTS, OUT / "rlt"], skip=why, timeout=10800,
         expect=[r"^replay REPRODUCED$", r"^RESULT PASS$"])
    step("19b-engine-tally", [PY, "-I", KT / "rlt/engine_tally.py", OUT / "rlt", OUT / "engines.json"], skip=why, expect=[r"^RESULT PASS$"])
    step("20-rlt-rv", [rpy, KT / "rlt/run_rv.py", EXPORTS, OUT / "rv"], skip=why, timeout=7200, expect=[r"^RESULT PASS$"])

outcomes = {s["outcome"] for s in steps}
overall = "FAIL" if "FAIL" in outcomes else "INCONCLUSIVE" if outcomes != {"PASS"} else "PASS"
head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
dirty = subprocess.run(["git", "status", "--porcelain"], cwd=ROOT, capture_output=True, text=True).stdout.splitlines()
summary = {"format": "rlt-kf-002/reproduction/1", "overall": overall, "scope": "core" if CORE else "full", "commit": head,
           "working_tree_changes": dirty, "host": platform.platform(), "python": platform.python_version(), "steps": steps}
(OUT / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
print(f"REPRODUCTION {overall} (scope {summary['scope']}, commit {head[:12]}, {len(dirty)} local changes)")
sys.exit({"PASS": 0, "FAIL": 1, "INCONCLUSIVE": 3}[overall])

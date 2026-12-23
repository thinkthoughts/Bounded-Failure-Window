"""RLT-KF-003: reproduce every step from a clean clone and write one log per step.

Usage (from anywhere):  python3 rlt-kf-003/scripts/reproduce.py OUT_DIR [--core | --engines]
Needs git and elan on PATH. Scopes:
  --core     sources, independent check, Lean, axioms, controls, exports.
  --engines  the same, and the direct replay by OxiLean and Nanoda, OxiLean's statement comparison, and RLT's statement
             digests of the challenge. Needs about 6 GB of free memory.
  (none)     the same, and RLT's digests of the proof export, the RLT SDK workspace and RLT-RV reconciliation; started only
             when at least 14 GB are available, and are NOT_RUN otherwise.
The last two need RLT_SDK_PYTHON (rlt-sdk 0.1.0.dev3), RLT_SDK_OXILEAN_VERIFY and RLT_SDK_NANODA_PERDECL.

Step outcomes: PASS, FAIL, TIMEOUT, KILLED (ended by a signal, e.g. out of memory: no verdict), NOT_RUN. Overall: FAIL if a step failed; INCONCLUSIVE if one timed out, was
killed or did not run; else PASS. The overall line names the scope. Exit status 0, 1 or 3.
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
LEAN = KT / "lean"
sys.path.insert(0, str(KT / "scripts"))
from targets import LEAN_TOOLCHAIN, THESIS_COMMIT, TARGETS

args = [a for a in sys.argv[1:] if not a.startswith("--")]
CORE, ENGINES = "--core" in sys.argv, "--engines" in sys.argv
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
step("01-branch-and-baseline", [PY, "-I", KT / "scripts/check_upstream.py"], expect=[r"^RESULT PASS$"])
step("02-sources", [PY, "-I", KT / "sources/check_sources.py"], expect=[r"^RESULT PASS$"])
step("03-independent-check", [PY, "-I", KT / "symbolic/garbling_independent.py"], expect=[r"^RESULT PASS$"])

# Lean
step("04-lean-version", ["lake", "env", "lean", "--version"], cwd=LEAN,
     expect=[re.escape(LEAN_TOOLCHAIN.split(":v")[1]) + r".*8ace68f13a4e75a6379035dc8cb6366221ca8c1d"])
step("05-mathlib-cache", ["lake", "exe", "cache", "get"], cwd=LEAN)
step("06a-manifest-unchanged", ["git", "diff", "--exit-code", "--", "rlt-kf-003/lean/lake-manifest.json"])
step("06b-manifest-matches-001b", [PY, "-I", KT / "scripts/check_manifest.py"], expect=[r"^RESULT PASS$"])
step("07-lean-build", ["lake", "build", "RltKf003"], cwd=LEAN,
     expect=[r"AUDIT PASS: 142 constants, 76 theorems, permitted axioms only", r"^Build completed successfully"])
std = r" depends on axioms: \[propext, Classical\.choice, Quot\.sound\]"
step("08-print-axioms", ["lake", "env", "lean", "../controls/PrintAxioms.lean"], cwd=LEAN,
     expect=[rf"'RLT\.KF003\.{t}'{std}" for t in ("lemma76a_printed", "lemma76a_transferred", "causal_transferred", "markov_mse_le")])
step("09-failing-scripts", [PY, "-I", KT / "scripts/run_controls.py"], cwd=LEAN, expect=[r"^RESULT PASS$"])
prefix = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=LEAN, capture_output=True, text=True).stdout.strip() \
    if shutil.which("lake") else ""
step("10a-leanchecker-proofs", ["lake", "env", f"{prefix}/bin/leanchecker", "RltKf003.Garbling"], cwd=LEAN)
step("10b-leanchecker-controls", ["lake", "env", f"{prefix}/bin/leanchecker", "RltKf003.Controls"], cwd=LEAN)
step("11-challenge-build", ["lake", "build", "ChallengeG", "ChallengeGWrong", "ChallengeGCarriers"], cwd=LEAN,
     expect=[r"declaration uses `sorry`", r"^Build completed successfully"])
step("12a-challenge-generated", [PY, "-I", KT / "scripts/make_challenge.py"], expect=[rf"wrote ChallengeG\.lean with {len(TARGETS)} statements"])
step("12b-challenge-unchanged", ["git", "diff", "--exit-code", "--", "rlt-kf-003/lean"])
step("13-exports", [PY, KT / "scripts/export.py", EXPORTS], cwd=LEAN)
step("14-exports-registered", [PY, "-I", KT / "scripts/check_exports.py", EXPORTS], expect=[r"^RESULT PASS$"])

if not CORE:
    need = ("RLT_SDK_PYTHON", "RLT_SDK_OXILEAN_VERIFY", "RLT_SDK_NANODA_PERDECL")
    absent = [v for v in need if not os.environ.get(v)]
    why = f"not set: {', '.join(absent)}" if absent else None
    rpy = os.environ.get("RLT_SDK_PYTHON", "python3")
    step("15-backends", [rpy, KT / "rlt/record_backends.py", OUT / "backends.json"], skip=why, expect=[r"^RESULT PASS$"])
    step("16-engine-replay", [PY, "-I", KT / "rlt/engine_replay.py", EXPORTS, OUT / "engine-replay.json"], skip=why, timeout=7200,
         expect=[r"^RESULT PASS$"])
    step("17-statement-digests-challenge", [rpy, KT / "rlt/statement_digests.py", EXPORTS, "--check", "challenge"], skip=why,
         expect=[r"^RESULT PASS$"])
if not CORE and not ENGINES:
    free = int(re.search(r"MemAvailable:\s+(\d+)", Path("/proc/meminfo").read_text())[1]) / 2**20
    if not why and free < 14:
        why = f"{free:.1f} GB of memory available, 14 GB needed"
    step("17b-statement-digests-solution", [rpy, KT / "rlt/statement_digests.py", EXPORTS, "--check", "solution"], skip=why,
         expect=[r"^RESULT PASS$"])
    step("18-rlt-workspace", [rpy, KT / "rlt/run_workspace.py", EXPORTS, OUT / "rlt"], skip=why, timeout=10800,
         expect=[r"^replay REPRODUCED$", r"^RESULT PASS$"])
    step("18b-engine-tally", [PY, "-I", KT / "rlt/engine_tally.py", OUT / "rlt", OUT / "engines.json"], skip=why, expect=[r"^RESULT PASS$"])
    step("19-rlt-rv", [rpy, KT / "rlt/run_rv.py", EXPORTS, OUT / "rv"], skip=why, timeout=10800, expect=[r"^RESULT PASS$"])

outcomes = {s["outcome"] for s in steps}
overall = "FAIL" if "FAIL" in outcomes else "INCONCLUSIVE" if outcomes != {"PASS"} else "PASS"
head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
dirty = subprocess.run(["git", "status", "--porcelain"], cwd=ROOT, capture_output=True, text=True).stdout.splitlines()
summary = {"format": "rlt-kf-003/reproduction/1", "overall": overall, "scope": "core" if CORE else "engines" if ENGINES else "full", "commit": head,
           "working_tree_changes": dirty, "host": platform.platform(), "python": platform.python_version(), "steps": steps}
(OUT / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
print(f"REPRODUCTION {overall} (scope {summary['scope']}, commit {head[:12]}, {len(dirty)} local changes)")
sys.exit({"PASS": 0, "FAIL": 1, "INCONCLUSIVE": 3}[overall])

"""RLT-KF-001D: reproduce every step from a clean clone and write one log per step.

Usage (from anywhere):  python3 rlt-kf-001d-stochastic/scripts/reproduce.py OUT_DIR [--core]
Needs Python 3.10 or later, and git and elan on PATH. With --core: sources, independent check, Lean, axioms, controls, exports. Without it, also the
direct replay by OxiLean and Nanoda, one export in one process at a time; that needs RLT_SDK_PYTHON (rlt-sdk 0.1.0.dev3),
RLT_SDK_OXILEAN_VERIFY and RLT_SDK_NANODA_PERDECL. The RLT SDK workspace and RLT-RV are deferred by agreement and have no step here.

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
if sys.version_info < (3, 10):
    sys.exit("Python 3.10 or later is needed")
print(f"Python {platform.python_version()}", flush=True)
step("01-branch-and-baseline", [PY, "-I", KT / "scripts/check_upstream.py"], expect=[r"^RESULT PASS$"])
step("01r-seals-unchanged", [PY, "-I", KT / "r1/check_seals.py"], expect=[r"^RESULT PASS$"])
step("02-sources", [PY, "-I", KT / "sources/check_sources.py"], expect=[r"^RESULT PASS$"])
step("03-independent-check", [PY, "-I", KT / "symbolic/relay_independent.py"], expect=[r"^RESULT PASS$"])

# Lean
step("04-lean-version", ["lake", "env", "lean", "--version"], cwd=LEAN,
     expect=[re.escape(LEAN_TOOLCHAIN.split(":v")[1]) + r".*8ace68f13a4e75a6379035dc8cb6366221ca8c1d"])
step("05-mathlib-cache", ["lake", "exe", "cache", "get"], cwd=LEAN)
step("06a-manifest-unchanged", ["git", "diff", "--exit-code", "--", "rlt-kf-001d-stochastic/lean/lake-manifest.json"])
step("06b-manifest-matches-001b", [PY, "-I", KT / "scripts/check_manifest.py"], expect=[r"^RESULT PASS$"])
step("07-lean-build", ["lake", "build", "RltKf001D"], cwd=LEAN,
     expect=[r"AUDIT PASS: 244 constants, 129 theorems, permitted axioms only", r"^Build completed successfully"])
std = r" depends on axioms: \[propext, Classical\.choice, Quot\.sound\]"
step("08-print-axioms", ["lake", "env", "lean", "../controls/PrintAxioms.lean"], cwd=LEAN,
     expect=[rf"'RLT\.KF001D\.{t}'{std}" for t in ("error_equation", "proposition_3_1", "stationary_variance", "exists_brownian", "exists_relay")])
step("09-failing-scripts", [PY, "-I", KT / "scripts/run_controls.py"], cwd=LEAN, expect=[r"^RESULT PASS$"])
prefix = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=LEAN, capture_output=True, text=True).stdout.strip() \
    if shutil.which("lake") else ""
# One module per process: all six in one process peaked near 5.7 GB and were killed on an 8 GB machine.
for letter, m in zip("abcdef", ("Pathwise", "Moments", "Law", "Relay", "Existence", "Controls")):
    step(f"10{letter}-leanchecker-{m.lower()}", ["lake", "env", f"{prefix}/bin/leanchecker", f"RltKf001D.{m}"], cwd=LEAN)
step("11-challenge-build", ["lake", "build", "ChallengeD", "ChallengeDWrong", "ChallengeDCarriers"], cwd=LEAN,
     expect=[r"declaration uses `sorry`", r"^Build completed successfully"])
step("12a-challenge-generated", [PY, "-I", KT / "scripts/make_challenge.py"], expect=[rf"wrote ChallengeD\.lean with {len(TARGETS)} statements"])
step("12b-challenge-unchanged", ["git", "diff", "--exit-code", "--", "rlt-kf-001d-stochastic/lean"])
step("13-exports", [PY, KT / "scripts/export.py", EXPORTS], cwd=LEAN)
step("14-exports-registered", [PY, "-I", KT / "scripts/check_exports.py", EXPORTS], expect=[r"^RESULT PASS$"])
step("14r-export-check-regression", [PY, "-I", KT / "r1/regression.py", EXPORTS],
     expect=[r"^PASS  R1-C5b", r"^RESULT PASS$"])

if not CORE:
    need = ("RLT_SDK_PYTHON", "RLT_SDK_OXILEAN_VERIFY", "RLT_SDK_NANODA_PERDECL")
    absent = [v for v in need if not os.environ.get(v)]
    why = f"not set: {', '.join(absent)}" if absent else None
    step("15-backends", [os.environ.get("RLT_SDK_PYTHON", "python3"), KT / "rlt/record_backends.py", OUT / "backends.json"], skip=why,
         expect=[r"^RESULT PASS$"])
    step("16-engine-replay", [PY, "-I", KT / "rlt/engine_replay.py", EXPORTS, OUT / "engine-replay.json"], skip=why, timeout=10800,
         expect=[r"^RESULT PASS$"])

outcomes = {s["outcome"] for s in steps}
overall = "FAIL" if "FAIL" in outcomes else "INCONCLUSIVE" if outcomes != {"PASS"} else "PASS"
head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
dirty = subprocess.run(["git", "status", "--porcelain"], cwd=ROOT, capture_output=True, text=True).stdout.splitlines()
summary = {"format": "rlt-kf-001d-stochastic/reproduction/1", "overall": overall, "scope": "core" if CORE else "engines", "commit": head,
           "working_tree_changes": dirty, "host": platform.platform(), "python": platform.python_version(), "steps": steps}
(OUT / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
print(f"REPRODUCTION {overall} (scope {summary['scope']}, commit {head[:12]}, {len(dirty)} local changes)")
sys.exit({"PASS": 0, "FAIL": 1, "INCONCLUSIVE": 3}[overall])

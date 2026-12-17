"""RLT-KF-001B: run the scripts that must fail, and check that each fails for its registered reason.

FS-..  Lean must reject the script. Whether the statement is true is recorded separately (column 'statement').
AX-..  Lean accepts the proof; the only errors must come from the axiom audit.
A control that passes, or fails for another reason, makes this program fail.
Usage (from rlt-kf-001/lean): python3 -I ../scripts/run_controls.py
"""
import re
import subprocess
import sys
from pathlib import Path

CONTROLS = Path(__file__).resolve().parents[1] / "controls"
EXPECT = {
    "FS01_true_statement_failed_script.lean": ("true (KF-T1)", r"Tactic `rfl` failed", False),
    "FS02_false_statement_rejected.lean": ("false (nc05)", r"Type mismatch", False),
    "FS03_missing_hypothesis_rejected.lean": ("false (nc11)", r"failed to prove positivity/nonnegativity", False),
    "AX01_sorry.lean": ("false (nc05 witness)", r"AUDIT FAIL: RLT\.KF001\.ax01 depends on sorryAx", True),
    "AX02_new_axiom.lean": ("false (nc05)", r"AUDIT FAIL: RLT\.KF001\.crossing_at_one is a declared axiom", True),
}


def main():
    found = {p.name for p in CONTROLS.glob("*.lean")} - {"PrintAxioms.lean"}
    ok = found == set(EXPECT)
    if not ok:
        print("FAIL  control files differ from the register:", sorted(found ^ set(EXPECT)))
    for name, (truth, pattern, audit) in EXPECT.items():
        cp = subprocess.run(["lake", "env", "lean", str(CONTROLS / name)], capture_output=True, text=True, timeout=1200)
        out = cp.stdout + cp.stderr
        errors = re.findall(r"error: (.*)", out)
        good = cp.returncode != 0 and bool(re.search(pattern, out)) and bool(errors)
        if audit:
            good &= all(e.startswith("AUDIT FAIL") for e in errors)
        ok &= good
        print(f"{'PASS' if good else 'FAIL'}  {name}: exit {cp.returncode}, {'audit refusal' if audit else 'Lean rejection'}, "
              f"statement {truth}")
        for e in errors:
            print(f"        error: {e[:160]}")
    print("RESULT", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

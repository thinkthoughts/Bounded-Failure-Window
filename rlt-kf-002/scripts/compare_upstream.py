"""Compare a fresh run of upstream T10.1, T10.6 and T13 C2 rows 15 and 16 with the results recorded at 99ff3d16.
The recorded verdicts are the expectation, the recorded FAIL of T10.6 included: PASS here means "reproduced", not "upstream passed".
Counts, verdicts and class tables must be equal; high-precision errors must keep their order of magnitude; Monte Carlo
(float64, platform dependent) must keep its verdict.
Usage: python3 -I compare_upstream.py SCRATCH_CLONE"""
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from targets import THESIS_COMMIT

fresh = lambda p: json.loads((Path(sys.argv[1]) / p).read_text("utf-8"))
pinned = lambda p: json.loads(subprocess.run(["git", "show", f"{THESIS_COMMIT}:{p}"], cwd=ROOT, capture_output=True, check=True).stdout)
ok = True


def row(name, good, note=""):
    global ok
    ok &= good
    print(f"{'PASS' if good else 'FAIL'}  {name}  {note}")


p = "classification/t10/results/t10_1.json"
a, b = fresh(p), pinned(p)
row("T10.1 every symbolic row", json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True), "identical to the record")
p = "classification/t10/results/t10_6.json"
a, b = fresh(p), pinned(p)
for part in ("routes", "shape", "classes", "relay", "mc", "regression"):
    row(f"T10.6 {part}: verdict", a[part]["pass"] == b[part]["pass"], f"{'pass' if a[part]['pass'] else 'FAIL, as recorded'}")
row("T10.6 overall verdict", a["pass"] is False and b["pass"] is False, "FAIL, as recorded (zero-limit criterion only)")
row("T10.6 zero-limit criterion", a["shape"]["zero_literal_pass"] == b["shape"]["zero_literal_pass"] == 0
    and a["shape"]["zero_supp_pass"] == b["shape"]["zero_supp_pass"] == 1000, "0 of 1000 literal, 1000 of 1000 supplementary")
row("T10.6 counts", all(a[k][j] == b[k][j] for k, j in (("routes", "n"), ("routes", "n_fail"), ("routes", "n_not_converged"),
    ("shape", "n_core_fail"), ("classes", "n_sets"), ("classes", "n_fail"), ("relay", "n_fail"))), "equal")
row("T10.6 largest route difference", float(a["routes"]["max_err"]) < 1e-13, f"{float(a['routes']['max_err']):.3g} (recorded "
    f"{float(b['routes']['max_err']):.3g})")
for r in (15, 16):
    p = f"classification/t13/results/c2_rows/row_{r}.json"
    a, b = fresh(p), pinned(p)
    keys = [k for k in b if k != "seconds"]
    row(f"T13 C2 row {r} {b['name']}", all(a[k] == b[k] for k in keys) and a["seconds"] != b["seconds"],
        f"recomputed, equal: {a['classes']}, flagged {a['flagged']}, persisting {a['persisting']}")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

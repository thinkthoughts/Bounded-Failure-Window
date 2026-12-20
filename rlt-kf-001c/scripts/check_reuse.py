"""Show that 001C reuses the accepted 001B definitions: the closure digests of floorVar, variance, nu, q and V agree in
(1) the accepted 001A/B challenge rlt-kf-001/lean/Challenge.lean, (2) ChallengeC.lean and (3) the 001C proof export.
Usage (from rlt-kf-001c/lean, after `lake build RltKf001C ChallengeC Challenge`): PYTHON_OF_RLT_SDK ../scripts/check_reuse.py OUT_DIR"""
import subprocess
import sys
from pathlib import Path

from rlt_rv.backends.lean_export import read

out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
names = ["RLT.KF001." + n for n in ("floorVar", "variance", "nu", "q", "V")]
prefix = subprocess.run(["lake", "env", "lean", "--print-prefix"], capture_output=True, text=True, check=True).stdout.strip()
rows = {}
for module in ("Challenge", "ChallengeC", "RltKf001C.Envelope"):
    path = out / f"defs-{module}.ndjson"
    with open(path, "wb") as fh:
        subprocess.run(["lake", "env", f"{prefix}/bin/leanexport", module, "--", *names], stdout=fh, check=True)
    exp = read(str(path))
    rows[module] = [exp.statement_closure_sha256(n)[0] for n in names]
ok = len({tuple(v) for v in rows.values()}) == 1
for i, n in enumerate(names):
    same = len({v[i] for v in rows.values()}) == 1
    print(f"{'PASS' if same else 'FAIL'}  {n} {rows['Challenge'][i]}")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

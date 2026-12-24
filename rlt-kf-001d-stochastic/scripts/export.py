"""Write the four lean4export files of RLT-KF-001D with the exporter bundled in the pinned Lean toolchain.
Usage (from rlt-kf-001d-stochastic/lean, after `lake build RltKf001D ChallengeDCarriers ChallengeDWrong`): python3 ../scripts/export.py OUT_DIR"""
import hashlib
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from targets import EXPORTS

out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
prefix = subprocess.run(["lake", "env", "lean", "--print-prefix"], capture_output=True, text=True, check=True).stdout.strip()
for name, (module, decls) in EXPORTS.items():
    with open(out / name, "wb") as fh:
        subprocess.run(["lake", "env", f"{prefix}/bin/leanexport", module, "--", *decls], stdout=fh, check=True)
    data = (out / name).read_bytes()
    print(f"{hashlib.sha256(data).hexdigest()}  {name}  {len(data)} bytes")

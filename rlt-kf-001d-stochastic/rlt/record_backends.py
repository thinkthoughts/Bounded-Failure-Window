"""Record which verification backends a run used, and hold them to the accepted 001C and 002 baseline.

Required: rlt-sdk 0.1.0.dev3 and rlt-rv 0.4.0; oxilean-verify 0.1.7 with lean4export format 3.1.0; a Nanoda build that is not the
patched candidate. Recorded without a verdict: executable digests (builds of one source differ between machines) and the
provenance files beside the executables. A missing provenance file is written down as ABSENT, never read as a failure or as proof
of identity.
Usage: PYTHON_OF_RLT_SDK rlt/record_backends.py OUT.json"""
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

import rlt_rv
import rlt_sdk
from rlt_rv.backends import nanoda

ox, nn = (Path(os.environ[k]).resolve() for k in ("RLT_SDK_OXILEAN_VERIFY", "RLT_SDK_NANODA_PERDECL"))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
load = lambda p: json.loads(p.read_text("utf-8")) if p.is_file() else "ABSENT"
ver = subprocess.run([str(ox), "--version"], capture_output=True, text=True).stdout
ident = nanoda.identify(nn).to_dict()
doc = {"format": "rlt-kf-001d-stochastic/backends/1",
       "sdk": {"rlt_sdk": rlt_sdk.__version__, "rlt_rv": rlt_rv.__version__, "python": sys.version.split()[0],
               "install_record": load(Path(sys.prefix).parent / "install.json")},
       "oxilean": {"executable_sha256": sha(ox), "version_output": ver, "provenance": load(ox.parent / "build-provenance.json")},
       "nanoda": {"executable_sha256": sha(nn), "identity": ident, "provenance": load(nn.parent / nanoda.PROVENANCE_NAME)}}
Path(sys.argv[1]).write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n")
rows = [("rlt-sdk 0.1.0.dev3", rlt_sdk.__version__ == "0.1.0.dev3", rlt_sdk.__version__),
        ("rlt-rv 0.4.0", rlt_rv.__version__ == "0.4.0", rlt_rv.__version__),
        ("oxilean-verify 0.1.7, NDJSON format 3.1.0", "oxilean-verify 0.1.7" in ver and "3.1.0" in ver, " ".join(ver.split()[:2])),
        ("nanoda is not the patched candidate", ident["variant"] in ("pinned", "unidentified"), f"variant {ident['variant']}")]
for name, good, got in rows:
    print(f"{'PASS' if good else 'FAIL'}  {name}: {got}")
inst = doc["sdk"]["install_record"]
print("NOTE  rlt-rv source commit", inst["rlt_rv"]["source_commit"] if inst != "ABSENT" else "ABSENT")
for k in ("oxilean", "nanoda"):
    print(f"NOTE  {k} executable {doc[k]['executable_sha256']}, provenance file {'ABSENT' if doc[k]['provenance'] == 'ABSENT' else 'recorded'}")
good = all(r[1] for r in rows)
print("RESULT", "PASS" if good else "FAIL")
sys.exit(0 if good else 1)

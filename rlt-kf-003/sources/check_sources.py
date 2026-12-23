"""RLT-KF-003: hold the registered sources to the files here. The PDF is identified by SHA-256, MD5 and size (Zenodo lists the last
two). When `pdftotext` (poppler) is installed, the registered passages are also looked up on their PDF pages, white space
normalised; when it is not, that comparison is reported as SKIPPED and the digest still fixes the bytes.
Usage: python3 -I check_sources.py      exit 0 and a last line "RESULT PASS" iff nothing registered differs"""
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
reg = json.loads((HERE / "sources.json").read_text("utf-8"))
ok = True


def row(good, text):
    global ok
    ok &= bool(good)
    print(f"{'PASS' if good else 'FAIL'}  {text}")


for f in reg["files"]:
    b = (ROOT / f["path"]).read_bytes()
    row(hashlib.sha256(b).hexdigest() == f["sha256"], f"{f['path']} sha256 {hashlib.sha256(b).hexdigest()}")
    if "md5" in f:
        row(hashlib.md5(b).hexdigest() == f["md5"] == f["zenodo"]["md5"] and len(b) == f["bytes"],
            f"MD5 and size equal the values recorded from Zenodo record {f['zenodo']['record']}")
    for word in f.get("absent", []):
        row(word not in b.decode("utf-8"), f"{f['path']} does not contain {word!r}")
for h in reg["history"]:
    b = subprocess.run(["git", "show", f"{h['commit']}:{h['path']}"], cwd=ROOT, capture_output=True, check=True).stdout
    row(hashlib.sha256(b).hexdigest() == h["sha256"], f"{h['note']}: sha256 {h['sha256']}")
row(reg["register"]["contains"] in (ROOT / reg["register"]["path"]).read_text("utf-8"), "repository register row 7.6a: to-verify")
if shutil.which("pdftotext"):
    for p in reg["pdf_passages"]:
        cp = subprocess.run(["pdftotext", "-layout", "-f", str(p["page"]), "-l", str(p["page"]), str(ROOT / reg["files"][0]["path"]), "-"],
                            capture_output=True, check=True)
        page = " ".join(cp.stdout.decode("utf-8").split())
        page = page.replace("mean- square", "mean-square")
        row(all(" ".join(t.split()) in page for t in p["text"]), f"{p['id']} PDF page {p['page']} (printed {p['printed']})")
else:
    print("SKIPPED  PDF passages: pdftotext is not installed; the PDF is identified by its digest")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

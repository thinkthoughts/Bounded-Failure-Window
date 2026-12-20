"""Write sources.json for RLT-KF-001C from the pinned files. Run once; check_sources.py then holds the register.
Usage: python3 -I make_sources.py > sources.json"""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TH, PG, T8 = "thesis/Thesis_Draft_full.md", "classification/t14/t14_partG.py", "classification/t8_symbolic.py"
# id, file, first line, last line, text that must occur, description
P = [
    ("S-1.2-OPT", TH, 27, 27, "The optimal gain never exceeds FΠ", "section 1.2, optimal gain bound announced"),
    ("S-3.2-DERIV", TH, 338, 344, "Two partial derivatives are used throughout", "section 3.2, the two partial derivatives of the surface"),
    ("S-3.4-ROOT", TH, 372, 378, "which has one positive root", "section 3.4, stationary condition, q⋆ and 𝒱⋆ = q⋆"),
    ("S-3.4-ENV", TH, 380, 380, "νq⋆²/4 = 1 − q⋆", "section 3.4, argument for 𝒱⋆ = q⋆ and the dimensional reading G⋆ = σ⋆²Π"),
    ("S-3.5", TH, 382, 390, "Proposition 3.5 (optimal gain)", "Proposition 3.5, Riccati root, G⋆, σ⋆², minimality and bounds"),
    ("S-3.6", TH, 392, 392, "Lemma 3.6 (single minimum in the gain)", "Lemma 3.6, single minimum in G"),
    ("S-3.5-PF", TH, 394, 394, "Proof of Proposition 3.5 and Lemma 3.6", "proof: ∂σ²/∂G, positive zero, limit F, q⋆ = 2(√(1+ν) − 1)/ν"),
    ("S-3.5-VER", TH, 396, 396, "Verification status: Proposition 3.5", "verification status printed for 3.5 and 3.6"),
    ("S-3.4-CONS", TH, 398, 402, "Three consequences follow at once", "the three consequences: unimodal section, q⋆ < 1, 𝒱⋆ from 1 to 0"),
    ("S-3.4-NU", TH, 404, 404, "From ∂𝒱/∂ν", "constant-q paths rise with ν when q > 2 and fall when q < 2"),
    ("S-4.1-SECTION", TH, 511, 515, "By Lemma 3.6 the section", "section 4.1, properties of the section q ↦ 𝒱(ν, q)"),
    ("U-G2", PG, 28, 29, "G2 dV/dq", "Task 14 Part G, the derivative rows (Task 14 form)"),
    ("U-G4", PG, 34, 38, "G4 V(q*) = q*", "Task 14 Part G, the q⋆ rows (form 2(√(1+ν) − 1)/ν, positive symbols)"),
    ("U-T8.1", T8, 1, 1, "T8.1: analytic checks", "Task 8 T8.1, cited by the thesis for Lemma 3.6"),
]
sha = lambda b: hashlib.sha256(b).hexdigest()
files, passages = {}, []
for pid, f, a, b, text, what in P:
    data = (ROOT / f).read_bytes()
    files[f] = sha(data)
    chunk = b"".join(data.splitlines(keepends=True)[a - 1:b])
    assert text in chunk.decode("utf-8"), pid
    passages.append({"id": pid, "file": f, "lines": [a, b], "what": what, "contains": text, "sha256": sha(chunk)})
print(json.dumps({"format": "rlt-kf-001c/sources/1", "work": "Holder, J. (2026), doi:10.5281/zenodo.23755886, CC BY 4.0",
                  "repository": "https://github.com/thinkthoughts/Bounded-Failure-Window",
                  "commit": "99ff3d16c88d8a65b24cc32129a87c2230d97be3",
                  "evidence_baseline": "fe9c1f04d77353424c83ce28f28cf061ddfd6a3f",
                  "inherits": "rlt-kf-001/sources/sources.json (S-3.1 to S-3.3, S-5.1), unchanged",
                  "files": [{"path": k, "sha256": v} for k, v in files.items()], "passages": passages},
                 indent=1, ensure_ascii=False))

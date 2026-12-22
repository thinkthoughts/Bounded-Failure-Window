"""Write sources.json for RLT-KF-002 from the pinned files. Run once; check_sources.py then holds the register.
Usage: python3 -I make_sources.py > sources.json"""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TH, T1, T6, D6, P10, C13 = ("thesis/Thesis_Draft_full.md", "classification/t10/t10_symbolic.py", "classification/t10/t10_tau.py",
                            "classification/t10/t10_tau_diag.py", "classification/PREREG_t10.md", "classification/t13/t13_audit_classes.py")
# id, file, first line, last line, text that must occur, description
P = [
    ("S-2.1-CONV", TH, 122, 130, "the failure set is open", "section 2.1, C1 to C5: open sweep domain, strict failure set, classes"),
    ("S-1.5-ROW", TH, 71, 71, "Correlation time τ, matched variance", "section 1.5, results table row for matched-variance τ"),
    ("S-6.4-RIC", TH, 855, 870, "Proposition 6.4 (optimal stationary error)", "Proposition 6.4 with proof: measurement differencing and the correlated-noise Riccati equation"),
    ("S-6.2-NOISE", TH, 919, 925, "Fix the noise variance v", "section 6.2, the matched-variance noise model"),
    ("S-6.10-ROOT", TH, 927, 935, "Proposition 6.10 (optimal filter at matched variance)", "Proposition 6.10, variance equation, coefficients and closed form"),
    ("S-6.10-1", TH, 937, 937, "P is strictly decreasing in A", "item 1: monotone in A, unimodal in τ, position and value of the maximum"),
    ("S-6.10-2", TH, 938, 938, "symmetric in log τ", "item 2: reciprocal symmetry"),
    ("S-6.10-3", TH, 939, 939, "as τ → ∞", "item 3: the two asymptotic relations"),
    ("S-6.10-4", TH, 940, 948, "the failure set is the window", "item 4: window, Empty, boundaries, product"),
    ("S-6.10-PF", TH, 950, 950, "multiplying by −τR\\_v gives the quadratic", "proof of Proposition 6.10"),
    ("S-6.11", TH, 954, 954, "Counterexample 6.11 (the optimal filter can window)", "Counterexample 6.11"),
    ("S-6.10-VER", TH, 976, 977, "Proposition 6.10: three routes agree", "verification status printed for 6.10 to 6.12"),
    ("S-A-REG", TH, 1561, 1562, "matched-variance-optimal", "Appendix A register rows 6.10 and 6.11"),
    ("U-T10.1h", T1, 102, 122, "(h) matched variance", "Task 10 T10.1, block (h): symbolic rows for matched variance"),
    ("U-T10.6-P", T6, 13, 24, "def P_rat(tau, lam, Sig, v)", "Task 10 T10.6, the closed form as upstream evaluates it"),
    ("U-T10.6-DIAG", D6, 1, 3, "zero-limit criterion", "Task 10 T10.6 diagnosis of the failed zero-limit criterion"),
    ("U-P10-T10.6", P10, 154, 182, "T10.6", "Task 10 pre-registration of T10.6"),
    ("U-T13-ROW16", C13, 42, 43, "tau var optimal", "Task 13 C2, stated class set of row 16 (matched-variance optimal: window, Empty)"),
]
sha = lambda b: hashlib.sha256(b).hexdigest()
files, passages = {}, []
for pid, f, a, b, text, what in P:
    data = (ROOT / f).read_bytes()
    files[f] = sha(data)
    chunk = b"".join(data.splitlines(keepends=True)[a - 1:b])
    assert text in chunk.decode("utf-8"), pid
    passages.append({"id": pid, "file": f, "lines": [a, b], "what": what, "contains": text, "sha256": sha(chunk)})
print(json.dumps({"format": "rlt-kf-002/sources/1", "work": "Holder, J. (2026), doi:10.5281/zenodo.23755886, CC BY 4.0",
                  "repository": "https://github.com/thinkthoughts/Bounded-Failure-Window",
                  "commit": "99ff3d16c88d8a65b24cc32129a87c2230d97be3",
                  "evidence_baseline": "4fb4059d841d407cb30bd7236c014f88cf1580a2",
                  "files": [{"path": k, "sha256": v} for k, v in files.items()], "passages": passages},
                 indent=1, ensure_ascii=False))

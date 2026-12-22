"""Write registration.json (rlt-ws/registration/1) for RLT-KF-002 from exports and repository files.

Run once per change of a registered artifact: a registration is never edited after a workspace uses it.
Usage: PYTHON rlt/make_registration.py EXPORT_DIR > rlt/registration.json
"""
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
KF = HERE.parent
ROOT = KF.parent
sys.path.insert(0, str(KF / "scripts"))
from targets import CONTROLS, DEFINITIONS, TARGETS, WRONG

STD = ["propext", "Classical.choice", "Quot.sound"]
EXP = Path(sys.argv[1])
# id, role, path in the workspace, file here
FILES = [
    ("SOLUTION", "lean-export", "inputs/lean/solution.ndjson", EXP / "solution.ndjson"),
    ("CONTROLS", "lean-export", "inputs/lean/controls.ndjson", EXP / "controls.ndjson"),
    ("ADMITTED", "lean-export", "inputs/lean/challenge-as-export.ndjson", EXP / "challenge.ndjson"),
    ("CHALLENGE", "lean-challenge", "inputs/lean/challenge.ndjson", EXP / "challenge.ndjson"),
    ("CHALLENGE-WRONG", "lean-challenge", "inputs/lean/challenge-wrong.ndjson", EXP / "challenge-wrong.ndjson"),
    ("THESIS", "source", "inputs/source/Thesis_Draft_full.md", ROOT / "thesis/Thesis_Draft_full.md"),
    ("SOURCES", "source", "inputs/source/sources.json", KF / "sources/sources.json"),
    ("REGISTRATION-DOC", "source", "inputs/source/REGISTRATION.md", KF / "REGISTRATION.md"),
    ("LEAN-PROOFS", "other", "inputs/lean/MatchedVariance.lean", KF / "lean/RltKf002/MatchedVariance.lean"),
    ("LEAN-CHALLENGE", "other", "inputs/lean/ChallengeT.lean", KF / "lean/ChallengeT.lean"),
    ("LEAN-MANIFEST", "other", "inputs/lean/lake-manifest.json", KF / "lean/lake-manifest.json"),
]
LOCAL = {p: str(f.relative_to(ROOT)) for _, _, p, f in FILES if not str(f).startswith(str(EXP))}


def verify(export, challenge, targets):
    return {"action": "verify", "export": export, "challenge": challenge, "targets": targets, "permitted_axioms": STD}


def obligation(id_, role, workflow, question, spec, native, fields=None, note=None):
    o = {"id": id_, "workflow": workflow, "role": role, "required": True, "question": question, "spec": spec,
         "expect": {"native": native, **({"fields": fields} if fields else {})}}
    return {**o, "note": note} if note else o


def engines(targets):
    f = {}
    for t in targets:
        for e in ("oxilean", "nanoda"):
            f[f"outcome:{e}:{t}"] = f[f"closure:{e}:{t}"] = "PASS"
        f[f"export_replay_class:{t}"] = "agree_pass"
    return f


reg = {
    "format": "rlt-ws/registration/1",
    "id": "RLT-KF-002",
    "title": "Correlation time at matched variance (Proposition 6.10, Counterexample 6.11): exact real algebra and analysis",
    "question": "Do the Lean proofs establish the registered statements on the positive root, its monotonicity and unimodality, "
                "the maximum, the reciprocal symmetry, the two ratio asymptotics, the failure window and its boundaries, empty "
                "failure sets and Counterexample 6.11, as statements about the printed formulas?",
    "parent": None,
    "pins": {"rlt_commit": "06763c72114953a9b1f2251b8e7d993aae9674a6",
             "outcome_spec": {"version": "1.0.0", "sha256": "dc77329df900cfbcdd7ae556afd5290df44db9af3913b699e7d40da5cc05ec0c"}},
    "budget": {"obligation_timeout_seconds": 3600, "max_artifact_bytes": 268435456},
    "artifacts": [{"id": i, "role": r, "path": p, "sha256": hashlib.sha256(f.read_bytes()).hexdigest(),
                   "bytes": f.stat().st_size, "required": True} for i, r, p, f in FILES],
    "obligations": [
        obligation("MV-VERIFY", "claim", "RLT-OP-003",
                   "Does the export replay for the statements of ChallengeT.lean, under the three standard axioms?",
                   verify("SOLUTION", "CHALLENGE", TARGETS), "VERIFIED_PASS",
                   {f"{k}:{t}": "PASS" for t in TARGETS for k in ("outcome", "closure")}),
        obligation("MV-DEFINITIONS", "claim", "RLT-OP-003",
                   "Are the eleven definitions of the proof export those of ChallengeT.lean?",
                   {"action": "correspond", "left": "CHALLENGE", "right": "SOLUTION", "profile": "kernel",
                    "targets": DEFINITIONS}, "CORRESPONDS"),
        obligation("MV-ENGINES", "claim", "RLT-OP-003",
                   "Do OxiLean and the pinned Nanoda build replay the export alike?",
                   {"action": "compare", "export": "SOLUTION", "targets": TARGETS, "engines": ["oxilean", "nanoda"]},
                   "COMPARED", engines(TARGETS)),
        obligation("NC-ENGINES", "claim", "RLT-OP-003",
                   "Do both engines replay the refutations of the altered statements?",
                   {"action": "compare", "export": "CONTROLS", "targets": CONTROLS, "engines": ["oxilean", "nanoda"]},
                   "COMPARED", engines(CONTROLS),
                   "Replay only: the statements of the refutations are read in NegativeControls.lean."),
        obligation("CT-MAXIMUM", "control", "RLT-OP-003",
                   "Is the proof of P(1/lam) = Sig v/(Sig + lam v) refused as a proof of P(1/lam) = Sig v/(Sig + v)?",
                   verify("SOLUTION", "CHALLENGE-WRONG", [WRONG]), "NOT_ESTABLISHED",
                   {f"outcome:{WRONG}": "PASS", f"requirement:{WRONG}:statement_correspondence": "FAILED"}),
        obligation("CT-ADMITTED", "control", "RLT-OP-003",
                   "Is an admitted proof of the right statement refused by the axiom policy?",
                   verify("ADMITTED", "CHALLENGE", [WRONG]), "NOT_ESTABLISHED",
                   {f"requirement:{WRONG}:axiom_policy": "FAILED"}),
        obligation("EV-INVENTORY", "claim", "RLT-OP-005",
                   "Are the thesis, the source register, the registration, the Lean files and the manifest the registered bytes?",
                   {"artifacts": ["THESIS", "SOURCES", "REGISTRATION-DOC", "LEAN-PROOFS",
                                  "LEAN-CHALLENGE", "LEAN-MANIFEST"]},
                   "INVENTORY_COMPLETE"),
    ],
    "physical_records": [
        {"id": "PH-MODEL", "artifact": "THESIS",
         "statement": "The differenced observation has the intensities of Propositions 6.4 and 6.10, the steady-state error covariance "
                      "is the positive root of the printed Riccati equation, and that root is optimal over all estimators. Premises, "
                      "recorded as stated."}],
    "limitations": [
        "Every Lean statement is exact algebra or real analysis about the printed formulas. None mentions a stochastic process.",
        "ChallengeT.lean is extracted mechanically from the statement lines of MatchedVariance.lean; that it says what the thesis says "
        "is a reading, recorded in CORRESPONDENCE.md and open to review.",
        "The RLT kernel checks arithmetic of the natural numbers. It has no real-number theory, so it establishes nothing here.",
        "Both engines read one export written by one exporter.",
        "The obligations follow the accepted 001C registration; their expected outcomes were fixed before the RLT-KF-002 workspace ran.",
    ],
}
print(json.dumps(reg, indent=1, ensure_ascii=False))

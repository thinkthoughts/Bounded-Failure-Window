"""Write registration.json (rlt-ws/registration/1) for RLT-KF-001 from exports and repository files.

Run once per change of a registered artifact: a registration is never edited after a workspace uses it.
Usage: python3 rlt/make_registration.py EXPORT_DIR > rlt/registration.json
"""
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / "scripts"))
from targets import CONTROLS, DEFINITIONS, PREFIX, TARGETS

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
    ("SOURCES", "source", "inputs/source/sources.json", HERE.parent / "sources/sources.json"),
    ("LEAN-NORMALFORM", "other", "inputs/lean/NormalForm.lean", HERE.parent / "lean/RltKf001/NormalForm.lean"),
    ("LEAN-CHALLENGE", "other", "inputs/lean/Challenge.lean", HERE.parent / "lean/Challenge.lean"),
    ("LEAN-MANIFEST", "other", "inputs/lean/lake-manifest.json", HERE.parent / "lean/lake-manifest.json"),
]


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


crossing = PREFIX + "one_lt_V_iff"
reg = {
    "format": "rlt-ws/registration/1",
    "id": "RLT-KF-001B",
    "title": "Normal Form of the white-noise relay: exact real algebra",
    "question": "Do the Lean proofs establish the registered statements of Theorem 3.2 and Corollary 3.3, boundary cases "
                "included, as statements about the printed variance formula?",
    "parent": None,
    "pins": {"rlt_commit": "06763c72114953a9b1f2251b8e7d993aae9674a6",
             "outcome_spec": {"version": "1.0.0", "sha256": "dc77329df900cfbcdd7ae556afd5290df44db9af3913b699e7d40da5cc05ec0c"}},
    "budget": {"obligation_timeout_seconds": 1800, "max_artifact_bytes": 134217728},
    "artifacts": [{"id": i, "role": r, "path": p, "sha256": hashlib.sha256(f.read_bytes()).hexdigest(),
                   "bytes": f.stat().st_size, "required": True} for i, r, p, f in FILES],
    "obligations": [
        obligation("NF-VERIFY", "claim", "RLT-OP-003",
                   "Does the export replay for the statements of Challenge.lean, under the three standard axioms?",
                   verify("SOLUTION", "CHALLENGE", TARGETS), "VERIFIED_PASS",
                   {f"{k}:{t}": "PASS" for t in TARGETS for k in ("outcome", "closure")}),
        obligation("NF-DEFINITIONS", "claim", "RLT-OP-003",
                   "Are the five definitions of the proof file those of Challenge.lean?",
                   {"action": "correspond", "left": "CHALLENGE", "right": "SOLUTION", "profile": "kernel",
                    "targets": DEFINITIONS}, "CORRESPONDS"),
        obligation("NF-ENGINES", "claim", "RLT-OP-003",
                   "Do OxiLean and the pinned Nanoda build replay the export alike?",
                   {"action": "compare", "export": "SOLUTION", "targets": TARGETS, "engines": ["oxilean", "nanoda"]},
                   "COMPARED", engines(TARGETS)),
        obligation("NC-ENGINES", "claim", "RLT-OP-003",
                   "Do both engines replay the refutations of the altered statements?",
                   {"action": "compare", "export": "CONTROLS", "targets": CONTROLS, "engines": ["oxilean", "nanoda"]},
                   "COMPARED", engines(CONTROLS),
                   "Replay only: the statements of the refutations are read in NegativeControls.lean."),
        obligation("CT-THRESHOLD", "control", "RLT-OP-003",
                   "Is the proof of threshold 2 refused as a proof of threshold 1?",
                   verify("SOLUTION", "CHALLENGE-WRONG", [crossing]), "NOT_ESTABLISHED",
                   {f"outcome:{crossing}": "PASS", f"requirement:{crossing}:statement_correspondence": "FAILED"}),
        obligation("CT-ADMITTED", "control", "RLT-OP-003",
                   "Is an admitted proof of the right statement refused by the axiom policy?",
                   verify("ADMITTED", "CHALLENGE", [crossing]), "NOT_ESTABLISHED",
                   {f"requirement:{crossing}:axiom_policy": "FAILED"}),
        obligation("EV-INVENTORY", "claim", "RLT-OP-005",
                   "Are the thesis text, the source register, the Lean files and the dependency manifest the registered bytes?",
                   {"artifacts": ["THESIS", "SOURCES", "LEAN-NORMALFORM", "LEAN-CHALLENGE", "LEAN-MANIFEST"]},
                   "INVENTORY_COMPLETE"),
    ],
    "physical_records": [
        {"id": "PH-MODEL", "artifact": "THESIS",
         "statement": "Proposition 3.1: the relay's stationary error is an Ornstein-Uhlenbeck process and its variance is the "
                      "printed formula. A premise of this study, recorded as stated."}],
    "limitations": [
        "Every Lean statement is exact algebra about the variance formula. None mentions a stochastic process.",
        "That Challenge.lean says what the thesis says is a reading, recorded in CORRESPONDENCE.md and open to review.",
        "The RLT kernel itself checks arithmetic of the natural numbers. It has no real-number theory, so it establishes nothing here.",
        "Both engines read one export written by one exporter.",
        "The registration was written after an exploratory replay of the solution export in the same session; its expectations are "
        "those of that run, and it is no pre-registration.",
    ],
}
print(json.dumps(reg, indent=1, ensure_ascii=False))

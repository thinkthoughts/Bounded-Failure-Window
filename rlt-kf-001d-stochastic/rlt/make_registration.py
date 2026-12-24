"""Write registration.json (rlt-ws/registration/1) for RLT-KF-001D from exports and repository files.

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
    ("THESIS", "source", "inputs/source/Holder_2026_Shape_Classification_of_Failure-Sets.pdf",
     ROOT / "thesis/Holder_2026_Shape_Classification_of_Failure-Sets.pdf"),
    ("SOURCES", "source", "inputs/source/sources.json", KF / "sources/sources.json"),
    ("REGISTRATION-DOC", "source", "inputs/source/REGISTRATION.md", KF / "REGISTRATION.md"),
    ("MODEL-DOC", "source", "inputs/source/MODEL_CORRESPONDENCE.md", KF / "MODEL_CORRESPONDENCE.md"),
    *[(f"LEAN-{n.upper()}", "other", f"inputs/lean/{n}.lean", KF / f"lean/RltKf001D/{n}.lean")
      for n in ("Pathwise", "Moments", "Law", "Relay", "Existence", "Controls")],
    ("LEAN-CHALLENGE", "other", "inputs/lean/ChallengeD.lean", KF / "lean/ChallengeD.lean"),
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
    "id": "RLT-KF-001D",
    "title": "Proposition 3.1 for the stochastic relay: error equation, finite-time law, stationary law and variance (KF-R09)",
    "question": "Do the Lean proofs derive the error equation of the constant-gain filter from the hidden state and the integrated "
                "observation, and the printed stationary variance from two independent Brownian motions?",
    "parent": None,
    "pins": {"rlt_commit": "06763c72114953a9b1f2251b8e7d993aae9674a6",
             "outcome_spec": {"version": "1.0.0", "sha256": "dc77329df900cfbcdd7ae556afd5290df44db9af3913b699e7d40da5cc05ec0c"}},
    "budget": {"obligation_timeout_seconds": 3600, "max_artifact_bytes": 536870912},
    "artifacts": [{"id": i, "role": r, "path": p, "sha256": hashlib.sha256(f.read_bytes()).hexdigest(),
                   "bytes": f.stat().st_size, "required": True} for i, r, p, f in FILES],
    "obligations": [
        obligation("KD-VERIFY", "claim", "RLT-OP-003",
                   "Does the export replay for the statements of ChallengeD.lean, under the three standard axioms?",
                   verify("SOLUTION", "CHALLENGE", TARGETS), "VERIFIED_PASS",
                   {f"{k}:{t}": "PASS" for t in TARGETS for k in ("outcome", "closure")}),
        obligation("KD-DEFINITIONS", "claim", "RLT-OP-003",
                   "Are the ten definitions of the proof export those of ChallengeD.lean?",
                   {"action": "correspond", "left": "CHALLENGE", "right": "SOLUTION", "profile": "kernel",
                    "targets": DEFINITIONS}, "CORRESPONDS"),
        obligation("KD-ENGINES", "claim", "RLT-OP-003",
                   "Do OxiLean and the pinned Nanoda build replay the export alike?",
                   {"action": "compare", "export": "SOLUTION", "targets": TARGETS, "engines": ["oxilean", "nanoda"]},
                   "COMPARED", engines(TARGETS)),
        obligation("NC-ENGINES", "claim", "RLT-OP-003",
                   "Do both engines replay the refutations of the altered statements?",
                   {"action": "compare", "export": "CONTROLS", "targets": CONTROLS, "engines": ["oxilean", "nanoda"]},
                   "COMPARED", engines(CONTROLS),
                   "Replay only: the statements of the refutations are read in Controls.lean."),
        obligation("CT-FACTOR", "control", "RLT-OP-003",
                   "Is the proof of Proposition 3.1 refused as a proof of the statement with twice the variance?",
                   verify("SOLUTION", "CHALLENGE-WRONG", [WRONG]), "NOT_ESTABLISHED",
                   {f"outcome:{WRONG}": "PASS", f"requirement:{WRONG}:statement_correspondence": "FAILED"}),
        obligation("CT-ADMITTED", "control", "RLT-OP-003",
                   "Is an admitted proof of the right statement refused by the axiom policy?",
                   verify("ADMITTED", "CHALLENGE", [WRONG]), "NOT_ESTABLISHED",
                   {f"requirement:{WRONG}:axiom_policy": "FAILED"}),
        obligation("EV-INVENTORY", "claim", "RLT-OP-005",
                   "Are the thesis, the source register, the registration, the Lean files and the manifest the registered bytes?",
                   {"artifacts": ["THESIS", "SOURCES", "REGISTRATION-DOC", "MODEL-DOC",
                                  *(f"LEAN-{n}" for n in ("PATHWISE", "MOMENTS", "LAW", "RELAY", "EXISTENCE", "CONTROLS")),
                                  "LEAN-CHALLENGE", "LEAN-MANIFEST"]},
                   "INVENTORY_COMPLETE"),
    ],
    "physical_records": [
        {"id": "PH-MODEL", "artifact": "THESIS",
         "statement": "A given sensor, filter or organism follows the relay equation with white noises of the printed intensities. "
                      "Outside this work, recorded as such."}],
    "limitations": [
        "White noise enters as the increments of Brownian motions and the observation in integrated form; that the page means this is "
        "a reading, confirmed by the author for the observation.",
        "Independence of the two noises, and of the initial values from them, is assumed and is unprinted at Proposition 3.1.",
        "Stationary means that the law at a single time is constant in time.",
        "That ChallengeD.lean says what the thesis says is a reading, recorded in CORRESPONDENCE.md and open to review.",
        "The RLT kernel checks arithmetic of the natural numbers. It has no measure theory, so it establishes nothing here.",
        "Both engines read one export written by one exporter.",
        "Prepared for the deferred SDK integration; no workspace has replayed this registration.",
    ],
}
print(json.dumps(reg, indent=1, ensure_ascii=False))

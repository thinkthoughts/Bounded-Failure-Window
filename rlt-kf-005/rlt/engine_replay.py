"""Replay the RLT-KF-005 exports directly with OxiLean and Nanoda, without the RLT SDK.

Full SDK integration is deferred by agreement with the author. This program starts the same executables with the arguments of the
SDK adapters at rlt-rv e3d413b8 (4 GiB address space, 512 MiB stack, one thread), one export in one process at a time, and reads
only their reports. It is a direct engine run, not an RLT SDK result.

Both engines see every record of both exports. Verdicts are counted apart: verified, unsupported, rejected, error. OxiLean also
compares statements: the proofs against the admitted challenge (must be ESTABLISHED), against Proposition 7.5(2) with the difference of the densities reversed and the
admitted file against itself (both must be NOT ESTABLISHED, for the registered reason).
Usage: python3 -I rlt/engine_replay.py EXPORT_DIR OUT.json     needs RLT_SDK_OXILEAN_VERIFY and RLT_SDK_NANODA_PERDECL"""
import hashlib
import json
import os
import resource
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from targets import CONTROLS, TARGETS, WRONG

EXP, OUT = Path(sys.argv[1]).resolve(), Path(sys.argv[2])
OX, NN = os.environ["RLT_SDK_OXILEAN_VERIFY"], os.environ["RLT_SDK_NANODA_PERDECL"]
STD = "propext,Classical.choice,Quot.sound"
doc, ok = {"format": "rlt-kf-005/engine-replay/1", "scope": "direct engine runs, not an RLT SDK result", "runs": {}}, True


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while block := f.read(1 << 22):
            h.update(block)
    return h.hexdigest()


def run(argv, timeout=1800):
    return subprocess.run([str(a) for a in argv], capture_output=True, timeout=timeout, preexec_fn=limits)


def row(good, name, text, data):
    global ok
    ok &= bool(good)
    doc["runs"][name] = data
    print(f"{'PASS' if good else 'FAIL'}  {name}: {text}", flush=True)


def oxilean(*args):
    cp = run([OX, "--no-color", "--quiet", "--json", "-", "--json-full", *args])
    return cp.returncode, json.loads(cp.stdout)


def nanoda(path):
    cfg = {"export_file_path": str(path), "unsafe_permit_all_axioms": True, "unpermitted_axiom_hard_error": False,
           "nat_extension": True, "string_extension": True, "num_threads": 1, "stack_size_bytes": 512 << 20,
           "print_success_message": False}
    with tempfile.NamedTemporaryFile("w", suffix=".json") as f:
        json.dump(cfg, f)
        f.flush()
        cp = run([NN, f.name])
    return cp.returncode, {(r := json.loads(l))["name"]: r["verdict"] for l in cp.stdout.decode().splitlines() if l.startswith('{"name"')}


for name, wanted in (("solution", TARGETS), ("controls", CONTROLS)):
    path = EXP / f"{name}.ndjson"
    digest = sha256(path)
    code, rep = oxilean(path)
    ox = {d["name"]: d["verdict"] for d in rep["decls"]}
    count = Counter(ox.values())
    row(code == 0 and set(count) == {"verified"} and set(wanted) <= set(ox) and rep["input"]["sha256"] == digest, f"oxilean {name}",
        f"exit {code}; {dict(count)}; the {len(wanted)} registered theorems among them {set(wanted) <= set(ox)}",
        {"exit": code, "sha256": digest, "verdicts": count, "totals": rep["totals"], "tool": rep["tool"]})
    ncode, nn = nanoda(path)
    ncount = Counter(nn.values())
    common = set(ox) & set(nn)
    disagree = sorted(n for n in common if ox[n] != nn[n])
    row(ncode == 0 and set(ncount) == {"verified"} and set(wanted) <= set(nn) and not disagree and set(ox) <= set(nn), f"nanoda {name}",
        f"exit {ncode}; {dict(ncount)}; the registered theorems among them {set(wanted) <= set(nn)}; "
        f"{len(common)} of {len(ox)} OxiLean records seen, {len(disagree)} disagreements",
        {"exit": ncode, "sha256": digest, "verdicts": ncount, "disagreements": disagree, "only_oxilean": len(set(ox) - set(nn))})

for left, right, names, want in (("solution", "challenge", TARGETS, "established"), ("solution", "challenge-wrong", [WRONG], "statement"),
                                 ("challenge", "challenge", TARGETS, "axiom")):
    code, rep = oxilean("--compare", EXP / f"{right}.ndjson", "--theorems", ",".join(names), "--axioms", STD, EXP / f"{left}.ndjson")
    c = rep["compare"]
    st = Counter(t["statement"] for t in c["targets"])
    facts = {"established": c["established"] and code == 0 and st == {"identical": len(names)} and not c["forbidden_axioms"] and not c["differ_count"],
             "statement": not c["established"] and code == 3 and st == {"differs": 1} and not c["forbidden_axioms"],
             "axiom": not c["established"] and code == 3 and c["forbidden_axioms"] == ["sorryAx"]}[want]
    row(facts, f"compare {left} with {right}",
        f"{'ESTABLISHED' if c['established'] else 'NOT ESTABLISHED'} (expected: {want}); statements {dict(st)}; "
        f"axioms used {c['axioms_used']}; forbidden {c['forbidden_axioms']}",
        {"exit": code, "established": c["established"], "statements": st, "axioms_used": c["axioms_used"],
         "forbidden_axioms": c["forbidden_axioms"], "challenge_declarations": c["challenge_declarations"],
         "challenge_identical": c["challenge_identical"], "closure_size": c["closure_size"]})
OUT.write_text(json.dumps(doc, indent=1) + "\n")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

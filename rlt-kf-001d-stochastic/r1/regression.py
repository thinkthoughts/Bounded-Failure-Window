"""RLT-KF-001D-R1: regression controls R1-C1 to R1-C6 for scripts/check_exports.py (finding KF-001D-F01). Standard library only.
Usage: python3 -I regression.py [EXPORT_DIR]     with EXPORT_DIR, R1-C5b also compares the four real exports with sha256sum.
Each control runs the shipped script itself, in a temporary copy of the layout, under the Python that runs this program.
Last line "RESULT PASS" iff every control has its registered outcome."""
import hashlib
import json
import platform
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

KT = Path(__file__).resolve().parents[1]
ORIGINAL = "76c22b9ed40dcb89e796600d86cd87ac2100e85d:rlt-kf-001d-stochastic/scripts/check_exports.py"
sys.path.insert(0, str(KT / "scripts"))
from check_exports import BLOCK, stream_sha256
from targets import EXPORTS

NAMES = sorted(EXPORTS)
ok = True


def report(good, text):
    global ok
    ok &= bool(good)
    print("PASS " if good else "FAIL ", text, flush=True)


def fips180(data):
    """SHA-256 written from FIPS 180-4, with its constants computed; shares no code with hashlib."""
    primes, n = [], 2
    while len(primes) < 64:
        if all(n % p for p in primes):
            primes.append(n)
        n += 1

    def root(x, k):                                  # floor of the k-th root
        lo, hi = 0, 1 << (x.bit_length() // k + 1)
        while lo < hi:
            mid = (lo + hi + 1) // 2
            lo, hi = (mid, hi) if mid ** k <= x else (lo, mid - 1)
        return lo
    M = 0xFFFFFFFF
    K = [root(p << 96, 3) & M for p in primes]
    H = [root(p << 64, 2) & M for p in primes[:8]]
    rot = lambda x, r: (x >> r | x << (32 - r)) & M
    msg = data + b"\x80" + bytes((55 - len(data)) % 64) + (8 * len(data)).to_bytes(8, "big")
    for i in range(0, len(msg), 64):
        w = [int.from_bytes(msg[i + 4 * j:i + 4 * j + 4], "big") for j in range(16)]
        for t in range(16, 64):
            s0 = rot(w[t - 15], 7) ^ rot(w[t - 15], 18) ^ w[t - 15] >> 3
            s1 = rot(w[t - 2], 17) ^ rot(w[t - 2], 19) ^ w[t - 2] >> 10
            w.append((w[t - 16] + s0 + w[t - 7] + s1) & M)
        a, b, c, d, e, f, g, h = H
        for t in range(64):
            t1 = h + (rot(e, 6) ^ rot(e, 11) ^ rot(e, 25)) + (e & f ^ ~e & M & g) + K[t] + w[t]
            t2 = (rot(a, 2) ^ rot(a, 13) ^ rot(a, 22)) + (a & b ^ a & c ^ b & c)
            a, b, c, d, e, f, g, h = (t1 + t2) & M, a, b, c, (d + t1) & M, e, f, g
        H = [(x + y) & M for x, y in zip(H, (a, b, c, d, e, f, g, h))]
    return "".join(f"{x:08x}" for x in H)


with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    good_files = {n: f"small stand-in for {n}\n".encode() * 50 for n in NAMES}
    good_reg = [(n, fips180(b)) for n, b in good_files.items()]
    count = 0

    def run(files, reg, script=None):
        global count
        count += 1
        box = tmp / str(count)
        for d in ("scripts", "rlt", "exports"):
            (box / d).mkdir(parents=True)
        shutil.copy(KT / "scripts/targets.py", box / "scripts")
        (box / "scripts/check_exports.py").write_bytes(script or (KT / "scripts/check_exports.py").read_bytes())
        challenge = dict(reg).get("challenge.ndjson")
        rows = [{"path": f"inputs/lean/{n}", "sha256": d} for n, d in reg]
        if reg:
            rows.append({"path": "inputs/lean/challenge-as-export.ndjson", "sha256": challenge})
        (box / "rlt/registration.json").write_text(json.dumps({"artifacts": rows}), "utf-8")
        for n, b in files.items():
            (box / "exports" / n).write_bytes(b)
        cp = subprocess.run([sys.executable, "-I", str(box / "scripts/check_exports.py"), str(box / "exports")],
                            capture_output=True, text=True)
        return cp.returncode, cp.stdout, cp.stderr

    def rejected(result, *needles):
        rc, out, err = result
        fails = [l for l in out.splitlines() if l.startswith("FAIL")]
        return (rc == 1 and out.endswith("RESULT FAIL\n") and err == "" and len(fails) == 1 and all(n in fails[0] for n in needles))

    rc, out, err = run(good_files, good_reg)
    report(rc == 0 and out.count("PASS  ") == 4 and out.endswith("RESULT PASS\n") and not err, "R1-C1 correct exports accepted")

    alter = {"one byte changed": lambda b: b[:7] + bytes([b[7] ^ 1]) + b[8:], "one byte appended": lambda b: b + b"\n",
             "truncated": lambda b: b[:-1]}
    for what, f in alter.items():
        hits = sum(rejected(run({**good_files, n: f(good_files[n])}, good_reg), f"  {n} ") for n in NAMES)
        report(hits == 4, f"R1-C2 {what}: {hits} of 4 rejected, the file named")
    hits = sum(rejected(run({k: v for k, v in good_files.items() if k != n}, good_reg), f"  {n} ", "missing export") for n in NAMES)
    report(hits == 4, f"R1-C3 missing export: {hits} of 4 rejected, the file named")

    bad = {"too short": lambda d: d[:-1], "too long": lambda d: d + "0", "non-hexadecimal": lambda d: "g" + d[1:], "uppercase": str.upper,
           "empty": lambda d: "", "null": lambda d: None, "surrounding space": lambda d: f" {d} ", "trailing newline": lambda d: d + "\n"}
    for what, f in bad.items():
        hits = sum(rejected(run(good_files, [(k, f(d) if k == n else d) for k, d in good_reg]), f"  {n} ", "malformed") for n in NAMES)
        report(hits == 4, f"R1-C4 registered digest {what}: {hits} of 4 rejected")
    hits = sum(rejected(run(good_files, [r for r in good_reg if r[0] != n]), "the register names") for n in NAMES)
    report(hits == 4, f"R1-C4 export left out of the register: {hits} of 4 rejected")
    report(rejected(run(good_files, []), "the register names"), "R1-C4 empty register rejected")

    vectors = {b"": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
               b"abc": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
               b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq":
               "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"}
    report(all(fips180(m) == d for m, d in vectors.items()), "R1-C5 the independent implementation reproduces 3 published vectors")
    sizes = [0, 1, 55, 56, 63, 64, 65, 119, 120, 128, 1000, BLOCK - 1, BLOCK, BLOCK + 1]
    same = 0
    for s in sizes:
        data = (bytes(range(251)) * (s // 251 + 1))[:s]
        (tmp / "f").write_bytes(data)
        same += stream_sha256(tmp / "f") == fips180(data)
    report(same == len(sizes), f"R1-C5a streaming digest = FIPS 180-4 implementation: {same} of {len(sizes)} sizes, 0 to {BLOCK + 1} bytes")

    original = subprocess.run(["git", "show", ORIGINAL], cwd=KT, capture_output=True, check=True).stdout
    rc, out, err = run(good_files, good_reg, original)
    if hasattr(hashlib, "file_digest"):
        print(f"INFO  the original script at 76c22b9: exit {rc}; this Python has hashlib.file_digest, so the finding is invisible here")
    else:
        report(rc == 1 and "has no attribute 'file_digest'" in err, "KF-001D-F01 reproduced: the original script ends with AttributeError here")

if len(sys.argv) > 1:
    same = 0
    for n in NAMES:
        path = Path(sys.argv[1]) / n
        tool = subprocess.run(["sha256sum", str(path)], capture_output=True, text=True).stdout.split()
        same += bool(tool) and tool[0] == stream_sha256(path)
    report(same == 4, f"R1-C5b streaming digest = coreutils sha256sum: {same} of 4 real exports")
else:
    print("INFO  R1-C5b left out: no EXPORT_DIR given")
print(f"R1-C6 executed under Python {platform.python_version()} ({platform.python_implementation()})")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)

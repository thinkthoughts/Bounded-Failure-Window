# RLT-KF-001D-R1 registration: finding KF-001D-F01

24 December 2026. Requested by Dan Hawkley. Committed before any correction. The 001D registration (`../REGISTRATION.md`, `../rlt/registration.json`) stays exactly as it is; R1 is recorded here.

- Publication pin (baseline of R1): `76c22b9ed40dcb89e796600d86cd87ac2100e85d`
- Original replay pin: `ce86756ec8dd26fa246c61ebdeeb20c68a42332b`

## Finding KF-001D-F01

**Python 3.10 incompatibility in `scripts/check_exports.py`.** Line 13 calls `hashlib.file_digest()`, which exists from Python 3.11. Under Python 3.10.12 stage 14 of the independent VPS reproduction ended with `AttributeError` before it had hashed any file.

| Record | Status | Where |
|---|---|---|
| Original VPS reproduction at `ce86756` | **FAIL, 22 of 23**; preserved | `evidence/vps-acceptance/run.log`, `run/logs/14-exports-registered.stderr.txt` |
| Supplementary streaming SHA-256 by Dan Hawkley | **PASS, 4 of 4** exports equal the registered digests | `evidence/vps-acceptance/export-sha256.txt`, `stage14-independent.log` |
| Corrected full reproduction | **outstanding** | R1, section VPS acceptance |

Manifest of that evidence: `7c9301e51ada2016fbdc5d570a045322ce6d71d4e7c1e4141dce0518100b45f2`. The two results stay separate: the supplementary PASS leaves the original FAIL in force.

- **Class**: verification tooling. The failure carries no information about the exports, the proofs or KF-R09.
- **Cause**: developer error. The developer run used Python 3.13.18 only, and the package named no minimum Python version.
- **Extent known at registration**: one call in the repository's Python files. All 13 Python files of the package parse under Python 3.10.

## Correction, fixed in advance

1. `scripts/check_exports.py`: `hashlib.sha256()` fed in blocks. Each registered digest must be 64 lowercase hexadecimal characters, and the registered file names must be exactly the four exports of `scripts/targets.py`; anything else is a FAIL with a message.
2. An audit of every Python file of the package against Python 3.10, by a static tool and by execution.
3. `scripts/reproduce.py`: records the Python version, and gains two steps, the regression controls below and the seal check. Every existing step keeps its name, command and expectations. The total becomes 25.
4. Minimum Python version stated in the README: 3.10.

## Regression controls

Each runs the shipped `check_exports.py` itself, in a temporary copy of the directory layout, with small files.

| ID | Case | Required outcome |
|---|---|---|
| R1-C1 | correct registered exports | exit 0, `RESULT PASS` |
| R1-C2 | an altered export: one byte changed, one byte appended, truncated; in each of the four files | exit 1, `RESULT FAIL`, the file named |
| R1-C3 | a missing export, each of the four | exit 1, `RESULT FAIL`, the file named, no traceback |
| R1-C4 | malformed registered digest: too short, too long, a non-hexadecimal character, uppercase, empty, null, surrounding space, trailing newline; an export left out of the register; an empty register | exit 1, `RESULT FAIL`, no traceback |
| R1-C5 | the streaming digest equals an independent SHA-256: (a) a pure-Python implementation of FIPS 180-4, itself checked on published vectors, for sizes around the 64-byte and the read-block boundaries; (b) coreutils `sha256sum`, on the four real exports | equal in every case |
| R1-C6 | execution under Python 3.10.12, and under the 3.13 of the original developer run | every control passes on both; versions recorded |

The regression program must itself reject the original `check_exports.py` under Python 3.10 (it reproduces the finding).

## Acceptance criteria

- **A1** All controls R1-C1 to R1-C6 pass.
- **A2** The correct exports of the corrected run have the digests registered in `rlt/registration.json`, which is unchanged since `76c22b9`.
- **A3** Between `76c22b9` and the corrected commit, no change to: `lean/`, `controls/`, `symbolic/`, `sources/`, `rlt/`, `evidence/run-ce86756/`, `evidence/vps-acceptance/`, `evidence/failed-runs/`, `REGISTRATION.md`, `MODEL_CORRESPONDENCE.md`, `CORRESPONDENCE.md`, `AUTHOR_QUESTIONS.md`, `scripts/targets.py`, and every file outside `rlt-kf-001d-stochastic/`. Every published `SHA256SUMS` verifies.
- **A4** A developer reproduction from a clean clone of the corrected commit under Python 3.10.12 passes every step.
- **A5** Independent VPS reproduction of the corrected commit by Dan Hawkley: **the gate**. Until it passes, the corrected full reproduction counts as outstanding.

If the audit finds an incompatibility inside a path frozen by A3, it is reported and left in place for a decision.

## Outside R1

Mathematical statements and proofs, the SDK workspace, RLT-RV, `main`, Theorem 7.6.

## Changes after registration

None at registration.

1. **R1-C4** also covers an export registered twice, through the exact comparison of names in the script; it has no control of its own.
2. **Original script under Python 3.13**: the call exists there, so the reproduction of the finding is asserted under 3.10 only.

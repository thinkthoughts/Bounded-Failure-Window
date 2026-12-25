# RLT-KF-001D-R1 report: finding KF-001D-F01

24 December 2026. Implementer: Claude, for Dan Hawkley.

| Commit | Role |
|---|---|
| `76c22b9ed40dcb89e796600d86cd87ac2100e85d` | publication pin, baseline of R1 |
| `6dae978368bfd7a32c4c01e648be5184276e7dba` | registration: finding, controls, acceptance criteria |
| `09b70521d095ba5209a862dad1d1571f3184f81c` | correction, regression controls, seal check: **the source to reproduce** |

## Status

| Record | Status |
|---|---|
| Original VPS reproduction, `ce86756` | **FAIL, 22 of 23** (stage 14); preserved |
| Supplementary export verification by Dan Hawkley | **PASS, 4 of 4**; a separate result |
| Developer reproduction of the correction, clean clone, Python 3.10.12 | **PASS, 25 of 25** ([evidence](../evidence/r1-run-09b7052)) |
| Independent VPS reproduction of the correction | **PASS, 25 of 25 (engine scope)**, Python 3.10.12 ([sealed evidence](https://github.com/thinkthoughts/Bounded-Failure-Window/tree/835c0b337d1aea51b33b380bcdbadb93bf812fff/rlt-kf-001d-stochastic/evidence/r1-vps-acceptance)) |
| Author correspondence | **accepted, 10/10** ([recipient-relayed summary](../AUTHOR_READING.md)); not RV-reconciled |
| Full SDK workspace, RLT-RV | NOT_RUN, deferred |

KF-R09 keeps its classification, "proved for the stated model": the finding concerns a checking script.

## Finding and correction

`scripts/check_exports.py` called `hashlib.file_digest()`, which Python has from 3.11. The developer run used 3.13 only, and the package named no minimum version. The script now feeds `hashlib.sha256()` in blocks of 1 MiB. It also requires each registered digest to be 64 lowercase hexadecimal characters and the register to name exactly the four exports.

`scripts/reproduce.py` prints the Python version and has two further steps: `01r-seals-unchanged` and `14r-export-check-regression`. The 23 earlier steps keep their names, commands and expectations.

## Python 3.10 audit

- **Static**, vermin 1.9.3 with target 3.10: before the correction one incompatibility, the finding; after it none ([log](../evidence/r1-regression/python-3.10-audit.txt)).
- **By execution**: all reproduction steps under 3.10.12. `rlt/make_registration.py`, which the reproduction leaves out, regenerates `rlt/registration.json` byte for byte under 3.10.12.
- **Outside this package**: the thesis scripts `verification/make_report.py` and `verification/t6_report.py` have syntax that Python 3.10 rejects (3.12 is needed). They are the author's, no RLT-KF step runs them, and they are left as they are. Worth a line to John Holder.

## Regression controls

`r1/regression.py`, under 3.10.12 and 3.13.18: RESULT PASS on both ([logs](../evidence/r1-regression)).

| ID | Outcome |
|---|---|
| R1-C1 correct exports | accepted |
| R1-C2 altered export (byte changed, byte appended, truncated) | 12 of 12 rejected, the file named |
| R1-C3 missing export | 4 of 4 rejected, the file named |
| R1-C4 malformed registered digest, 8 kinds | 32 of 32 rejected; an incomplete and an empty register rejected |
| R1-C5 independent SHA-256 | equal to a FIPS 180-4 implementation for 14 sizes from 0 to 1,048,577 bytes, and to coreutils `sha256sum` on the four real exports |
| R1-C6 Python versions | 3.10.12 and 3.13.18 |
| Finding | the original script ends with the reported `AttributeError` under 3.10.12 |

## Seals, sources and digests

`r1/check_seals.py` (step 01r), against `76c22b9`: no frozen file changed.

| Object | Git object, equal at both commits |
|---|---|
| `lean/` (every statement and proof) | `85fe8bb060062b605580bf65594f1c6d03a595e4` |
| `rlt/registration.json` (registered digests) | `ba23a8b98b61d9c1e31a5f11af9b5cc957d4fe5f` |
| `REGISTRATION.md` | `f8d8befa1d7c8b9016967d151f876721b810a8cf` |
| `evidence/vps-acceptance/` | `0a3b24feb28905d146156d48920d8ab05afaf4fa` |
| `evidence/run-ce86756/` | `f8cb013dbee047fbb8046545a2be686e7877c256` |

All 12 manifests published before R1 verify, and the manifest of the original VPS evidence has SHA-256 `7c9301e51ada2016fbdc5d570a045322ce6d71d4e7c1e4141dce0518100b45f2`. The four exports of the corrected run have the registered digests. `main` stays at `99ff3d16`.

## Acceptance criteria

A1, A2, A3 and A4 are met. **A5, the independent VPS reproduction, is met (engine scope).**

**Corrected independent VPS acceptance (24 December 2026): PASS, 25/25 stages (engine scope).** The clean replay of `09b70521d095ba5209a862dad1d1571f3184f81c` used Python 3.10.12; no local changes. Lean, leanchecker, direct OxiLean and pinned Nanoda replay passed, including export-registration and regression checks. [Sealed VPS evidence](https://github.com/thinkthoughts/Bounded-Failure-Window/tree/835c0b337d1aea51b33b380bcdbadb93bf812fff/rlt-kf-001d-stochastic/evidence/r1-vps-acceptance) at publication commit `835c0b337d1aea51b33b380bcdbadb93bf812fff`; [SHA256SUMS](https://github.com/thinkthoughts/Bounded-Failure-Window/blob/835c0b337d1aea51b33b380bcdbadb93bf812fff/rlt-kf-001d-stochastic/evidence/r1-vps-acceptance/SHA256SUMS) (58/58 published artifact hashes independently matched, manifest SHA-256 `922cfd26f6bddb0260e35cb0ad6792601d946b001c4796bb79ab2343e9024aec`). This artifact check is not another computational replay. The original [22/23 FAIL record](https://github.com/thinkthoughts/Bounded-Failure-Window/tree/76c22b9ed40dcb89e796600d86cd87ac2100e85d/rlt-kf-001d-stochastic/evidence/vps-acceptance) and separate 4/4 supplementary digest PASS remain unchanged. Author correspondence accepted (all ten readings; [recipient-relayed summary](../AUTHOR_READING.md)); full SDK workspace, RLT statement digests and RLT-RV are deferred/NOT_RUN. The original KF-R09 requirements matrix remains UNRESOLVED pending reconciliation; the separate mathematical classification is proved for the registered M1–M7 model, with stationary law at a single time. Theorem 7.6 and physical correspondence are not established.

## Independent VPS acceptance

30 to 40 minutes on two cores (the first VPS run took about 30), 12 GB of disk, 6 GB of free memory.

```sh
( set -euo pipefail; export RLT_SDK_PYTHON="${RLT_SDK_PYTHON:-$HOME/.local/share/rlt-sdk-dev3/venv/bin/python}" RLT_SDK_OXILEAN_VERIFY="${RLT_SDK_OXILEAN_VERIFY:-$HOME/.local/share/rlt-backends/oxilean/oxilean-verify}" RLT_SDK_NANODA_PERDECL="${RLT_SDK_NANODA_PERDECL:-$HOME/rlt-sdk-003-acceptance.Oedt2K/nanoda-pinned/rlt-oxi-nanoda-perdecl}"; for f in "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL"; do test -x "$f" || { echo "missing backend: $f"; exit 2; }; done; W=$(mktemp -d "$HOME/kf001d-r1-acceptance.XXXXXX"); cd "$W"; git clone -q --branch rlt-kf-001d-stochastic https://github.com/thinkthoughts/Bounded-Failure-Window src; git -C src -c advice.detachedHead=false checkout -q --detach 09b70521d095ba5209a862dad1d1571f3184f81c; git -C src rev-parse HEAD > source-commit.txt; date -u > timestamp-utc.txt; { uname -a; python3 -V; free -g; } > environment.txt; sha256sum "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL" > backend-sha256.txt; rc=0; python3 src/rlt-kf-001d-stochastic/scripts/reproduce.py "$W/run" 2>&1 | tee run.log || rc=$?; find source-commit.txt timestamp-utc.txt environment.txt backend-sha256.txt run.log run/summary.json run/backends.json run/engine-replay.json run/logs -type f 2>/dev/null | sort | xargs sha256sum > SHA256SUMS || true; echo "exit $rc; source $(cat source-commit.txt); evidence in $W"; exit $rc )
```

Accept when the log shows `REPRODUCTION PASS (scope engines, commit 09b70521d095, 0 local changes)` with 25 steps PASS, and the closing line begins `exit 0`.

# RLT-KF-001D-STOCHASTIC: Proposition 3.1 from the ground up (KF-R09)

The error equation of the constant-gain filter, derived from a hidden Ornstein–Uhlenbeck state and its integrated noisy observation; the finite-time mean, variance and law of the error; its one stationary law; and the printed variance formula. Everything starts from two independent Brownian motions, whose existence is proved as well.

Read first: [`REPORT.md`](REPORT.md). Model and premises: [`MODEL_CORRESPONDENCE.md`](MODEL_CORRESPONDENCE.md). Statement by statement: [`CORRESPONDENCE.md`](CORRESPONDENCE.md). Registration, made before the proofs: [`REGISTRATION.md`](REGISTRATION.md). Questions for the author: [`AUTHOR_QUESTIONS.md`](AUTHOR_QUESTIONS.md).

## Independent VPS acceptance

The first VPS run, at `ce86756`, ended FAIL with 22 of 23 steps: finding KF-001D-F01, a Python 3.11 call in `scripts/check_exports.py`. The corrected source is `09b7052`. Report: [`r1/REPORT.md`](r1/REPORT.md).

**Corrected independent VPS acceptance (24 December 2026): PASS, 25/25 stages (engine scope).** The clean replay of `09b70521d095ba5209a862dad1d1571f3184f81c` used Python 3.10.12; no local changes. Lean, leanchecker, direct OxiLean and pinned Nanoda replay passed, including export-registration and regression checks. [Sealed VPS evidence](https://github.com/thinkthoughts/Bounded-Failure-Window/tree/835c0b337d1aea51b33b380bcdbadb93bf812fff/rlt-kf-001d-stochastic/evidence/r1-vps-acceptance) at publication commit `835c0b337d1aea51b33b380bcdbadb93bf812fff`; [SHA256SUMS](https://github.com/thinkthoughts/Bounded-Failure-Window/blob/835c0b337d1aea51b33b380bcdbadb93bf812fff/rlt-kf-001d-stochastic/evidence/r1-vps-acceptance/SHA256SUMS) (58/58 published artifact hashes independently matched, manifest SHA-256 `922cfd26f6bddb0260e35cb0ad6792601d946b001c4796bb79ab2343e9024aec`). This artifact check is not another computational replay. The original [22/23 FAIL record](https://github.com/thinkthoughts/Bounded-Failure-Window/tree/76c22b9ed40dcb89e796600d86cd87ac2100e85d/rlt-kf-001d-stochastic/evidence/vps-acceptance) and separate 4/4 supplementary digest PASS remain unchanged. Author correspondence accepted (all ten readings; [recipient-relayed summary](AUTHOR_READING.md)); full SDK workspace, RLT statement digests and RLT-RV are deferred/NOT_RUN. The original KF-R09 requirements matrix remains UNRESOLVED pending reconciliation; the separate mathematical classification is proved for the registered M1–M7 model, with stationary law at a single time. Theorem 7.6 and physical correspondence are not established.

Python 3.10 or later, 30 to 40 minutes on two cores, 12 GB of disk, 6 GB of free memory:

```sh
( set -euo pipefail; export RLT_SDK_PYTHON="${RLT_SDK_PYTHON:-$HOME/.local/share/rlt-sdk-dev3/venv/bin/python}" RLT_SDK_OXILEAN_VERIFY="${RLT_SDK_OXILEAN_VERIFY:-$HOME/.local/share/rlt-backends/oxilean/oxilean-verify}" RLT_SDK_NANODA_PERDECL="${RLT_SDK_NANODA_PERDECL:-$HOME/rlt-sdk-003-acceptance.Oedt2K/nanoda-pinned/rlt-oxi-nanoda-perdecl}"; for f in "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL"; do test -x "$f" || { echo "missing backend: $f"; exit 2; }; done; W=$(mktemp -d "$HOME/kf001d-r1-acceptance.XXXXXX"); cd "$W"; git clone -q --branch rlt-kf-001d-stochastic https://github.com/thinkthoughts/Bounded-Failure-Window src; git -C src -c advice.detachedHead=false checkout -q --detach 09b70521d095ba5209a862dad1d1571f3184f81c; git -C src rev-parse HEAD > source-commit.txt; date -u > timestamp-utc.txt; { uname -a; python3 -V; free -g; } > environment.txt; sha256sum "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL" > backend-sha256.txt; rc=0; python3 src/rlt-kf-001d-stochastic/scripts/reproduce.py "$W/run" 2>&1 | tee run.log || rc=$?; find source-commit.txt timestamp-utc.txt environment.txt backend-sha256.txt run.log run/summary.json run/backends.json run/engine-replay.json run/logs -type f 2>/dev/null | sort | xargs sha256sum > SHA256SUMS || true; echo "exit $rc; source $(cat source-commit.txt); evidence in $W"; exit $rc )
```

It passes with 25 steps PASS and a closing line that begins `exit 0`. It keeps logs and digests in a new `kf001d-r1-acceptance` directory in your home.

## Resources

| Scope | Content | Time | Memory | Disk |
|---|---|---|---|---|
| `--core` | sources, independent check, Lean build, axiom audit, controls, `leanchecker`, exports, regression | about 12 min | about 5 GB | about 12 GB |
| none | the same, and the direct replay by OxiLean and Nanoda, one export per process | about 36 min | about 5 GB for Lean; engines peak near 1.8 GB | about 12 GB |

**Python 3.10 or later** is needed for every script; 3.10.12 and 3.13.18 are tested (finding KF-001D-F01, [`r1/`](r1/)).

Times are from a two-core machine and include the Mathlib cache download. The engines run under a 4 GiB address-space limit each. The memory-heavy steps of 003 (RLT's own export reader) are left out: full SDK and RLT-RV integration is deferred by agreement, and `rlt/` holds the prepared registration, requirements and claims. A step that is killed, times out or is not run makes the overall line `INCONCLUSIVE`: no verdict.

Lean alone: `cd rlt-kf-001d-stochastic/lean && lake exe cache get && lake build RltKf001D`.

## Contents

| Path | Content |
|---|---|
| `lean/ChallengeD.lean` | **the 28 statements on one page**, admitted: start a review here |
| `lean/RltKf001D/Pathwise.lean` | the integral equation for one path: solution and uniqueness |
| `lean/RltKf001D/Moments.lean` | mean and variance by Fubini, from the covariance of the noise |
| `lean/RltKf001D/Law.lean` | Gaussian law; existence and uniqueness of the stationary law |
| `lean/RltKf001D/Relay.lean` | the model, the error equation, Proposition 3.1, the limits |
| `lean/RltKf001D/Existence.lean` | a Brownian motion with continuous paths; the model for all parameters |
| `lean/RltKf001D/Controls.lean` | refutations of altered statements |
| `controls/` | 5 scripts that must fail, each for a registered reason |
| `symbolic/relay_independent.py` | independent computation, standard library only |
| `rlt/` | direct engine replay; prepared RLT registrations |

## Pins

Thesis PDF `d5e9e884…` at `99ff3d16`; baseline `d2e68b4b`; Lean v4.37.0 (`8ace68f1`); Mathlib `b19a33db`; the accepted packages `rlt-kf-001/lean` and `rlt-kf-001c/lean` by path; OxiLean 0.1.7 (`906967a9`); Nanoda `7aa17cf6`, variant `pinned`: the 003 configuration.

Code in this directory is offered under the repository's MIT license; the text under CC BY 4.0.

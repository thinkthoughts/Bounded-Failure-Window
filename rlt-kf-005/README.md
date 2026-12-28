# RLT-KF-005: Proposition 7.5(2), uniqueness of linear time-invariant garbling

If a filter h followed by independent noise turns one Gaussian observation of a signal into another, and the signal has power at almost every frequency, then the filter does nothing: h = δ, and the added noise has spectrum S_θ₁ − S_θ₂ ≥ 0. This directory proves it in Lean from the accepted 004 model.

Read first: [`REPORT.md`](REPORT.md). Registration, made before the proofs: [`REGISTRATION.md`](REGISTRATION.md). Statement by statement: [`CORRESPONDENCE.md`](CORRESPONDENCE.md). Questions for the author: [`AUTHOR_QUESTIONS.md`](AUTHOR_QUESTIONS.md).

## Independent VPS acceptance

**Independent VPS acceptance: 24/24 PASS (engine scope).** Clean source `14f6807d79a0d7ab415790fff9c4e69db67d0e47`, Python 3.10.12, exit 0, no local changes. [Published VPS evidence](https://github.com/thinkthoughts/Bounded-Failure-Window/tree/5044eb3a2e40a22ced63bf74598361061cd99271/rlt-kf-005/evidence/vps-acceptance): all 56 listed file hashes and the manifest were checked against the published repository bytes. Manifest SHA-256: `47506dafea50b6566938f426bfc95d19ba6d04bf1763155f33a7d17419b8af1f`. Author correspondence remains pending; full SDK workspace, RLT statement digests and RLT-RV remain NOT_RUN/deferred. No physical validation or RV reconciliation is claimed.

To reproduce again:

About 25 to 35 minutes on two cores, 13 GB of disk, 6 GB of free memory, Python 3.10 or later. The backend paths default to those of the earlier acceptances.

```sh
( set -euo pipefail; export RLT_SDK_PYTHON="${RLT_SDK_PYTHON:-$HOME/.local/share/rlt-sdk-dev3/venv/bin/python}" RLT_SDK_OXILEAN_VERIFY="${RLT_SDK_OXILEAN_VERIFY:-$HOME/.local/share/rlt-backends/oxilean/oxilean-verify}" RLT_SDK_NANODA_PERDECL="${RLT_SDK_NANODA_PERDECL:-$HOME/rlt-sdk-003-acceptance.Oedt2K/nanoda-pinned/rlt-oxi-nanoda-perdecl}"; for f in "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL"; do test -x "$f" || { echo "missing backend: $f"; exit 2; }; done; W=$(mktemp -d "$HOME/kf005-acceptance.XXXXXX"); cd "$W"; git clone -q --branch rlt-kf-005 https://github.com/thinkthoughts/Bounded-Failure-Window src; git -C src -c advice.detachedHead=false checkout -q --detach 14f6807d79a0d7ab415790fff9c4e69db67d0e47; git -C src rev-parse HEAD > source-commit.txt; date -u > timestamp-utc.txt; { uname -a; python3 -V; free -g; } > environment.txt; sha256sum "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL" > backend-sha256.txt; rc=0; python3 src/rlt-kf-005/scripts/reproduce.py "$W/run" 2>&1 | tee run.log || rc=$?; find source-commit.txt timestamp-utc.txt environment.txt backend-sha256.txt run.log run/summary.json run/backends.json run/engine-replay.json run/logs -type f 2>/dev/null | sort | xargs sha256sum > SHA256SUMS || true; echo "exit $rc; source $(cat source-commit.txt); evidence in $W"; exit $rc )
```

Accept when all of these hold:

1. the log shows 24 steps PASS;
2. its last line reads `REPRODUCTION PASS (scope engines, commit 14f6807d79a0, 0 local changes)`;
3. the closing line begins `exit 0`.

It keeps logs and digests in a new `kf005-acceptance` directory in your home. A step that is killed, times out or is not run makes the overall line `INCONCLUSIVE`: no verdict. With `--core`, `reproduce.py` leaves out the two engine steps.

Lean alone: `cd rlt-kf-005/lean && lake exe cache get && lake build RltKf005`.

## Contents

| Path | Content |
|---|---|
| `lean/ChallengeI.lean` | **the 17 statements on one page**, admitted: start a review here |
| `lean/RltKf005/Defs.lean` | the three classes of filter, "realises" |
| `lean/RltKf005/Spectra.lean` | uniqueness of transfer functions and densities |
| `lean/RltKf005/Transfer.lean` | cross-spectra, H = 1, the identity |
| `lean/RltKf005/Noise.lean` | balance of the spectra, density, sign and law of n, causality |
| `lean/RltKf005/Impulse.lean` | impulse responses, h = δ, **Proposition 7.5(2)**, the equivalence |
| `lean/RltKf005/Band.lean` | a band-limited signal, for a control |
| `lean/RltKf005/Controls.lean` | counterexamples to altered hypotheses |
| `controls/` | 5 scripts that must fail, each for a registered reason |
| `independent/garbling_independent.py` | independent computation, standard library only |
| `rlt/` | direct engine replay; prepared RLT registrations |
| `evidence/` | sealed developer runs |

## Pins

Thesis PDF `d5e9e884…` at `99ff3d16`; baseline `62757990`; Lean v4.37.0 (`8ace68f1`); Mathlib `b19a33db`; the accepted packages 001A/B, 001C, 001D, 003 and 004 by path; OxiLean 0.1.7 (`906967a9`); Nanoda `7aa17cf6`, variant `pinned`. Full RLT SDK workspace, RLT statement digests and RLT-RV are deferred by agreement: NOT_RUN.

Code in this directory is offered under the repository's MIT license; the text under CC BY 4.0.

## Agreed research order

Corollary 7.3 comes next, then a joint decision on SDK/RV integration, then Corollary 7.4 and the sharpness results 7.8 and 7.9.

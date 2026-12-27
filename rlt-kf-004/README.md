# RLT-KF-004: Theorem 7.6, the orderings coincide for Gaussian noise

For observations of one stationary Gaussian signal in additive stationary Gaussian noise, four orderings are the same: causal garbling, dominance of the noise spectra, added independent Gaussian noise, and garbling of whole paths. This directory proves it in Lean from the model, with the existence of the model.

Read first: [`REPORT.md`](REPORT.md). Registration, made before the proofs: [`REGISTRATION.md`](REGISTRATION.md). Statement by statement: [`CORRESPONDENCE.md`](CORRESPONDENCE.md). Questions for the author: [`AUTHOR_QUESTIONS.md`](AUTHOR_QUESTIONS.md).

## Independent VPS acceptance

**Independent VPS acceptance: 28/28 PASS (engine scope).** A separate clean VPS replay of `f5face0ebab66479cbc477f6c281b987c790270e` exited 0 with no local changes. The sealed [VPS evidence](https://github.com/thinkthoughts/Bounded-Failure-Window/tree/5abd5615191181bc48d4fb70aab4ddac0659da13/rlt-kf-004/evidence/vps-acceptance) was published at `5abd5615191181bc48d4fb70aab4ddac0659da13`; all 64 listed file digests and the manifest were independently checked against the published copies. Manifest SHA-256: `17731da0d42f94b609b9154b8be595e49177fe124f3ad7eb66016229362c0a00`.

Theorem 7.6 is proved for the registered Gaussian model; all twelve author-correspondence readings are accepted ([recipient-relayed record](AUTHOR_READING.md), December 27, 2026). Full RLT SDK workspace, RLT statement digests and RLT-RV remain NOT_RUN (deferred by agreement). This is not an RV-reconciled result or physical validation. Earlier sealed evidence and requirements matrices are unchanged.

To reproduce the engine-scope run again, use the command below and verify the resulting evidence manifest separately.

About 25 to 35 minutes on two cores, 12 GB of disk, 6 GB of free memory:

```sh
( set -euo pipefail; export RLT_SDK_PYTHON="${RLT_SDK_PYTHON:-$HOME/.local/share/rlt-sdk-dev3/venv/bin/python}" RLT_SDK_OXILEAN_VERIFY="${RLT_SDK_OXILEAN_VERIFY:-$HOME/.local/share/rlt-backends/oxilean/oxilean-verify}" RLT_SDK_NANODA_PERDECL="${RLT_SDK_NANODA_PERDECL:-$HOME/rlt-sdk-003-acceptance.Oedt2K/nanoda-pinned/rlt-oxi-nanoda-perdecl}"; for f in "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL"; do test -x "$f" || { echo "missing backend: $f"; exit 2; }; done; W=$(mktemp -d "$HOME/kf004-acceptance.XXXXXX"); cd "$W"; git clone -q --branch rlt-kf-004 https://github.com/thinkthoughts/Bounded-Failure-Window src; git -C src -c advice.detachedHead=false checkout -q --detach f5face0ebab66479cbc477f6c281b987c790270e; git -C src rev-parse HEAD > source-commit.txt; date -u > timestamp-utc.txt; { uname -a; python3 -V; free -g; } > environment.txt; sha256sum "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL" > backend-sha256.txt; rc=0; python3 src/rlt-kf-004/scripts/reproduce.py "$W/run" 2>&1 | tee run.log || rc=$?; find source-commit.txt timestamp-utc.txt environment.txt backend-sha256.txt run.log run/summary.json run/backends.json run/engine-replay.json run/logs -type f 2>/dev/null | sort | xargs sha256sum > SHA256SUMS || true; echo "exit $rc; source $(cat source-commit.txt); evidence in $W"; exit $rc )
```

It passes with 28 steps PASS, the line `REPRODUCTION PASS (scope engines, commit f5face0ebab6, 0 local changes)` and a closing line that begins `exit 0`. It keeps logs and digests in a new `kf004-acceptance` directory in your home.

## Resources

| Scope | Content | Time | Memory | Disk |
|---|---|---|---|---|
| `--core` | sources, seals, independent check, Lean build, axiom audit, controls, `leanchecker`, exports | about 10 min | about 5 GB | about 12 GB |
| none | the same, and the direct replay by OxiLean and Nanoda, one export per process | about 24 min | about 5 GB for Lean; engines about 2 GB | about 12 GB |

**Python 3.10 or later.** Times are from a two-core machine and include the Mathlib cache download. Engines run under a 4 GiB address-space limit each. RLT SDK workspace, RLT statement digests and RLT-RV are deferred by agreement; `rlt/` holds the prepared registration, requirements and claims. A step that is killed, times out or is not run makes the overall line `INCONCLUSIVE`: no verdict.

Lean alone: `cd rlt-kf-004/lean && lake exe cache get && lake build RltKf004`.

## Contents

| Path | Content |
|---|---|
| `lean/ChallengeH.lean` | **the 28 statements on one page**, admitted: start a review here |
| `lean/RltKf004/Defs.lean` | the model and the four orderings |
| `lean/RltKf004/Gauss.lean` | Gaussian families, the conditional mean as a projection, uniqueness of laws |
| `lean/RltKf004/Spectral.lean` | uniqueness and density of trigonometric families; from integrals to spectra |
| `lean/RltKf004/Model.lean`, `Smoothing.lean` | transforms of signal functionals; the smoothing error formula |
| `lean/RltKf004/Existence.lean`, `Signal.lean` | noise of every density; the Ornstein–Uhlenbeck signal on ℝ |
| `lean/RltKf004/Orderings.lean`, `Levy.lean` | the arrows, Theorem 7.6, the printed alternative |
| `lean/RltKf004/Bridge.lean` | process-level links to 001D |
| `lean/RltKf004/Controls.lean` | counterexamples to altered statements |
| `controls/` | 5 scripts that must fail, each for a registered reason |
| `independent/orderings_independent.py` | independent computation, standard library only |
| `rlt/` | direct engine replay; prepared RLT registrations |

## Pins

Thesis PDF `d5e9e884…` at `99ff3d16`; baseline `261cabed`; Lean v4.37.0 (`8ace68f1`); Mathlib `b19a33db`; the accepted packages 001A/B, 001C, 001D and 003 by path; OxiLean 0.1.7 (`906967a9`); Nanoda `7aa17cf6`, variant `pinned`.

Code in this directory is offered under the repository's MIT license; the text under CC BY 4.0.

## Agreed next research order

Proposition 7.5(2), then Corollary 7.3, then a joint decision on SDK/RV integration, followed by Corollary 7.4 and sharpness results 7.8–7.9. These are planned stages, not proved results of 004. See [author reading](AUTHOR_READING.md).

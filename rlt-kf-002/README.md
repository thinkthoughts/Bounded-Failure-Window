# RLT-KF-002: correlation time at matched variance

Formal verification of Proposition 6.10 and Counterexample 6.11 of the thesis as exact statements about the printed formulas: the positive root of A(τ)P² + BP − C = 0, its strict unimodality in τ with the unique maximum Σv/(Σ + λv) at τ = 1/λ, the symmetry in log τ, both asymptotic relations, the failure window (τ₋, τ₊), and the empty failure sets at and above the maximum.

Registration, made before the proofs: [`REGISTRATION.md`](REGISTRATION.md). Statement by statement: [`CORRESPONDENCE.md`](CORRESPONDENCE.md). Results and limits: [`REPORT.md`](REPORT.md). Questions for the author: [`AUTHOR_QUESTIONS.md`](AUTHOR_QUESTIONS.md).

That the printed Riccati equation governs the steady-state error covariance, and that its positive root is optimal over all estimators, are premises. No physical claim is made.

## Independent VPS acceptance

One command. It needs git, uv, elan and the accepted 001C backends, about 15 GB of free disk and 4 GB of free memory; allow roughly an hour (the developer run took 38 minutes, and the 001C workspace step took twice as long on the VPS as on the development machine). The backend paths default to those of the 001C acceptance; export the variables first if they moved. It runs in a subshell, so a failure leaves the terminal open.

```sh
( set -euo pipefail; export RLT_SDK_PYTHON="${RLT_SDK_PYTHON:-$HOME/.local/share/rlt-sdk-dev3/venv/bin/python}" RLT_SDK_OXILEAN_VERIFY="${RLT_SDK_OXILEAN_VERIFY:-$HOME/.local/share/rlt-backends/oxilean/oxilean-verify}" RLT_SDK_NANODA_PERDECL="${RLT_SDK_NANODA_PERDECL:-$HOME/rlt-sdk-003-acceptance.Oedt2K/nanoda-pinned/rlt-oxi-nanoda-perdecl}"; for f in "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL"; do test -x "$f" || { echo "missing backend: $f"; exit 2; }; done; W=$(mktemp -d "$HOME/kf002-acceptance.XXXXXX"); cd "$W"; git clone -q --branch rlt-kf-002 https://github.com/thinkthoughts/Bounded-Failure-Window src; git -C src -c advice.detachedHead=false checkout -q --detach 9292324dcc1c9cbdf42241bf0fadca625a6b3a94; git -C src rev-parse HEAD > source-commit.txt; date -u > timestamp-utc.txt; uname -a > environment.txt; sha256sum "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL" > backend-sha256.txt; rc=0; python3 src/rlt-kf-002/scripts/reproduce.py "$W/run" 2>&1 | tee run.log || rc=$?; find source-commit.txt timestamp-utc.txt environment.txt backend-sha256.txt run.log run/summary.json run/backends.json run/engines.json run/logs run/rlt/replay.json run/rlt/ws/reports run/rlt/ws/freeze run/rv/rv/reports -type f 2>/dev/null | sort | xargs sha256sum > SHA256SUMS || true; echo "exit $rc; source $(cat source-commit.txt); evidence in $W"; exit $rc )
```

Accept when the last `REPRODUCTION` line reads `REPRODUCTION PASS (scope full, commit 9292324dcc1c, 0 local changes)` with 32 steps PASS, and the closing line begins `exit 0`. `REPRODUCTION INCONCLUSIVE` means that a step timed out, was killed or did not run: no verdict. The files named in `SHA256SUMS` are the evidence to seal. Commits after `9292324` on this branch add only this section, `REPORT.md` and `evidence/`.

## Reproduce without the RLT steps

```sh
git clone --branch rlt-kf-002 https://github.com/thinkthoughts/Bounded-Failure-Window
python3 Bounded-Failure-Window/rlt-kf-002/scripts/reproduce.py /tmp/kf002 --core
```

Lean alone: `cd rlt-kf-002/lean && lake exe cache get && lake build RltKf002`. The backends are built from pinned sources as described in [`../rlt-kf-001/README.md`](../rlt-kf-001/README.md).

## Contents

| Path | Content |
|---|---|
| `REGISTRATION.md` | sources, definitions, hypotheses, targets and controls, committed before any proof |
| `sources/` | passages of the thesis and of upstream Tasks 10 and 13 by line range and digest, and their check |
| `lean/ChallengeT.lean` | **the 46 statements on one page**, admitted: start a review here |
| `lean/RltKf002/MatchedVariance.lean` | definitions and proofs |
| `lean/RltKf002/NegativeControls.lean` | 27 refutations of altered statements |
| `lean/RltKf002/Audit.lean` | axiom audit; a violation fails the build |
| `controls/` | 5 scripts that must fail, each for a registered reason; `PrintAxioms.lean` |
| `symbolic/matched_variance_independent.py` | exact and high-precision check, standard library only |
| `rlt/` | RLT SDK registration, RLT-RV requirements, submission, runners, backend record |
| `scripts/` | reproduction, exports, branch guard, comparison with the recorded upstream results |
| `evidence/` | the recorded clean-clone developer run |

## Pins

Thesis `99ff3d16`; baseline `4fb4059d`; Lean v4.37.0 (`8ace68f1`); Mathlib `b19a33db`; SymPy 1.14.0, mpmath 1.3.0, NumPy 2.5.3, SciPy 1.18.1 for the upstream runs; RLT SDK 0.1.0.dev3 and RLT-RV 0.4.0 at rlt-rv `e3d413b8`; RLT kernel `06763c72`; OxiLean 0.1.7 (`906967a9`); Nanoda `7aa17cf6`, variant `pinned`. This is the accepted 001C configuration; no newer integration was compared.

Code in this directory is offered under the repository's MIT license; the text under CC BY 4.0.

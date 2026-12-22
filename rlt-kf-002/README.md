# RLT-KF-002: correlation time at matched variance

Formal verification of Proposition 6.10 and Counterexample 6.11 of the thesis as exact statements about the printed formulas: the positive root of A(τ)P² + BP − C = 0, its strict unimodality in τ with the unique maximum Σv/(Σ + λv) at τ = 1/λ, the symmetry in log τ, both asymptotic relations, the failure window (τ₋, τ₊), and the empty failure sets at and above the maximum.

Registration, made before the proofs: [`REGISTRATION.md`](REGISTRATION.md). Statement by statement: [`CORRESPONDENCE.md`](CORRESPONDENCE.md). Results and limits: [`REPORT.md`](REPORT.md). Questions for the author: [`AUTHOR_QUESTIONS.md`](AUTHOR_QUESTIONS.md).

That the printed Riccati equation governs the steady-state error covariance, and that its positive root is optimal over all estimators, are premises. No physical claim is made.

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

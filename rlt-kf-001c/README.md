# RLT-KF-001C: derivatives and optimal envelope of the Normal Form

Formal verification of the partial derivatives of 𝒱(ν, q), the stationary point q⋆(ν) = 2/(1 + √(1 + ν)), the envelope identity 𝒱(ν, q⋆) = q⋆, monotonicity and boundary behaviour, and the algebraic parts of Proposition 3.5 and Lemma 3.6, on the accepted 001A/B definitions. Registration (made before the proofs): [`REGISTRATION.md`](REGISTRATION.md). Statement by statement: [`CORRESPONDENCE.md`](CORRESPONDENCE.md). Results and limits: [`REPORT.md`](REPORT.md). Questions for the author: [`AUTHOR_QUESTIONS.md`](AUTHOR_QUESTIONS.md).

Every result is about the printed formulas. That the variance formula is the relay's stationary variance (Proposition 3.1), and that the Riccati root is the Kalman–Bucy optimum over all estimators, are premises.

## Reproduce from a clean clone

Linux x86_64 with git, Python 3.10+, [uv](https://docs.astral.sh/uv/) and [elan](https://github.com/leanprover/elan); about 10 GB of disk for Mathlib. With the accepted RLT SDK 0.1.0.dev3 backends installed (see `../rlt-kf-001/README.md` for building them from pinned sources):

```sh
git clone --branch rlt-kf-001c https://github.com/thinkthoughts/Bounded-Failure-Window
export RLT_SDK_PYTHON=…/rlt-sdk-dev3/venv/bin/python RLT_SDK_OXILEAN_VERIFY=…/oxilean-verify RLT_SDK_NANODA_PERDECL=…/rlt-oxi-nanoda-perdecl
python3 Bounded-Failure-Window/rlt-kf-001c/scripts/reproduce.py /tmp/kf001c           # add --core to leave out the SDK steps
```

The last line is `REPRODUCTION PASS (scope full, …)`. Logs, exit codes and digests are in `/tmp/kf001c`.

Lean alone: `cd rlt-kf-001c/lean && lake exe cache get && lake build RltKf001C`. The package requires the 001A/B package by path (`../../rlt-kf-001/lean`) and pins Mathlib at the same commit.

## Contents

| Path | Content |
|---|---|
| `REGISTRATION.md` | sources, definitions, domains, targets and controls, committed before any proof |
| `sources/` | passages of the thesis and of upstream Part G by line range and digest, and their check |
| `lean/ChallengeC.lean` | **the 57 statements on one page**, admitted: start a review here |
| `lean/RltKf001C/Envelope.lean` | definitions and proofs |
| `lean/RltKf001C/NegativeControls.lean` | 22 refutations of altered statements |
| `lean/RltKf001C/Audit.lean` | axiom audit; a violation fails the build |
| `controls/` | 5 scripts that must fail, each for a registered reason; `PrintAxioms.lean` |
| `symbolic/envelope_independent.py` | exact arithmetic check, standard library only |
| `rlt/` | RLT SDK registration, RLT-RV requirements, submission and runners |
| `scripts/` | reproduction, exports, upstream/baseline guard, manifest and reuse checks |
| `evidence/` | the recorded clean-clone run |

## Pins

Unchanged from 001A/B: thesis `99ff3d16`; Lean v4.37.0 (`8ace68f1`); Mathlib `b19a33db`; SymPy 1.14.0 and mpmath 1.3.0 for Part G; RLT SDK 0.1.0.dev3 and RLT-RV 0.4.0+sdk003 at rlt-rv `e3d413b8`; RLT kernel `06763c72`; OxiLean 0.1.7 (`906967a9`); Nanoda `7aa17cf6`, variant `pinned`. Evidence baseline: `fe9c1f04`.

Code in this directory is offered under the repository's MIT license; the text under CC BY 4.0.

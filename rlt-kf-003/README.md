# RLT-KF-003: Lemma 7.6a and the conditional-expectation step of the information ordering

Formal verification of Lemma 7.6a of the published v1.1 thesis on Mathlib's measure theory: the lemma as printed; the step from Y′ to Y_θ₁ that Theorem 7.6 uses and the lemma leaves out; conditional expectation as an L² projection; the role of independence; the causal version at each t.

Registration, made before the proofs: [`REGISTRATION.md`](REGISTRATION.md). Statement by statement: [`CORRESPONDENCE.md`](CORRESPONDENCE.md). Results and limits: [`REPORT.md`](REPORT.md). Questions for the author: [`AUTHOR_QUESTIONS.md`](AUTHOR_QUESTIONS.md).

**Theorem 7.6 stays unverified.** That a studied sweep satisfies the garbling hypotheses, and every Gaussian or spectral statement, are premises.

## Reproduce

```sh
git clone --branch rlt-kf-003 https://github.com/thinkthoughts/Bounded-Failure-Window
python3 Bounded-Failure-Window/rlt-kf-003/scripts/reproduce.py /tmp/kf003 --engines
```

| Scope | Content | Needs |
|---|---|---|
| `--core` | sources, independent check, Lean build, axiom audit, controls, `leanchecker`, exports | git, elan, about 4 GB of free memory |
| `--engines` | the same, the direct replay by OxiLean and Nanoda, OxiLean's statement comparison, RLT's statement digests of the challenge | the accepted 002 backends, about 6 GB |
| none | the same, RLT's statement digests of the proof export, the RLT SDK workspace and RLT-RV reconciliation | about 14 GB (estimate); **no completed clean run so far** |

Allow about 15 GB of disk. The last two scopes read `RLT_SDK_PYTHON`, `RLT_SDK_OXILEAN_VERIFY` and `RLT_SDK_NANODA_PERDECL`, as in 002; the backends are built as described in [`../rlt-kf-001/README.md`](../rlt-kf-001/README.md). A step that is killed, times out or is not run makes the overall line `INCONCLUSIVE`: no verdict.

Lean alone: `cd rlt-kf-003/lean && lake exe cache get && lake build RltKf003`.

## Contents

| Path | Content |
|---|---|
| `REGISTRATION.md`, `sources/` | authoritative statement, discrepancies, claims, targets and controls; PDF digest and passages, and their check |
| `lean/ChallengeG.lean` | **the 21 statements on one page**, admitted: start a review here |
| `lean/RltKf003/Garbling.lean` | definitions and proofs |
| `lean/RltKf003/Controls.lean` | 10 refutations of altered statements and one strict instance |
| `lean/RltKf003/Audit.lean` | axiom audit; a violation fails the build |
| `lean/RltKf003/Carriers.lean`, `lean/ChallengeGCarriers.lean` | the statements repeated as definitions, for the exports only |
| `controls/` | 5 scripts that must fail, each for a registered reason; `PrintAxioms.lean` |
| `symbolic/garbling_independent.py` | exact rational computation, standard library only |
| `rlt/` | direct engine replay; RLT SDK registration, RLT-RV requirements and runners |
| `scripts/` | reproduction, exports, branch guard |

## Pins

Thesis PDF `d5e9e884…` at `99ff3d16`; baseline `fb53e7c0`; Lean v4.37.0 (`8ace68f1`); Mathlib `b19a33db`; RLT SDK 0.1.0.dev3 and RLT-RV 0.4.0 at rlt-rv `e3d413b8`; RLT kernel `06763c72`; OxiLean 0.1.7 (`906967a9`); Nanoda `7aa17cf6`, variant `pinned`: the accepted 002 configuration.

Code in this directory is offered under the repository's MIT license; the text under CC BY 4.0.

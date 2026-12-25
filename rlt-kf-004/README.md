# RLT-KF-004: Theorem 7.6, the orderings coincide for Gaussian noise

For observations of one stationary Gaussian signal in additive stationary Gaussian noise, four orderings are the same: causal garbling, dominance of the noise spectra, added independent Gaussian noise, and garbling of whole paths. This directory proves it in Lean from the model, with the existence of the model.

Read first: [`REPORT.md`](REPORT.md). Registration, made before the proofs: [`REGISTRATION.md`](REGISTRATION.md). Statement by statement: [`CORRESPONDENCE.md`](CORRESPONDENCE.md). Questions for the author: [`AUTHOR_QUESTIONS.md`](AUTHOR_QUESTIONS.md).

## Independent VPS acceptance

@@ACC@@

## Resources

| Scope | Content | Time | Memory | Disk |
|---|---|---|---|---|
| `--core` | sources, seals, independent check, Lean build, axiom audit, controls, `leanchecker`, exports | @@CORE@@ | about 5 GB | about 12 GB |
| none | the same, and the direct replay by OxiLean and Nanoda, one export per process | @@FULL@@ | about 5 GB for Lean; engines about 2 GB | about 12 GB |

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

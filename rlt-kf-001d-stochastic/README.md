# RLT-KF-001D-STOCHASTIC: Proposition 3.1 from the ground up (KF-R09)

The error equation of the constant-gain filter, derived from a hidden Ornstein–Uhlenbeck state and its integrated noisy observation; the finite-time mean, variance and law of the error; its one stationary law; and the printed variance formula. Everything starts from two independent Brownian motions, whose existence is proved as well.

Read first: [`REPORT.md`](REPORT.md). Model and premises: [`MODEL_CORRESPONDENCE.md`](MODEL_CORRESPONDENCE.md). Statement by statement: [`CORRESPONDENCE.md`](CORRESPONDENCE.md). Registration, made before the proofs: [`REGISTRATION.md`](REGISTRATION.md). Questions for the author: [`AUTHOR_QUESTIONS.md`](AUTHOR_QUESTIONS.md).

## Independent VPS acceptance

The command is added with the recorded run.

## Resources

| Scope | Content | Time | Memory | Disk |
|---|---|---|---|---|
| `--core` | sources, independent check, Lean build, axiom audit, controls, `leanchecker`, exports | added with the recorded run | about 4 GB | about 12 GB |
| none | the same, and the direct replay by OxiLean and Nanoda, one export per process | added with the recorded run | about 4 GB; engines peak near 1.8 GB | about 12 GB |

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

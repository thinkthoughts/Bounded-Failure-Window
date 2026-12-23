# K2-R09 — author reading

Author: John Holder. Response relayed by recipient Dan Hawkley after the 002 independent VPS publication. This is a summary of the author email, not a direct author submission, signature or machine check.

Reviewed publication: `90ef2f2141191f58ebb2ef0e42959b0cc1fe1e2d`. Clean replay pin: `9292324dcc1c9cbdf42241bf0fadca625a6b3a94`. Registered source: `99ff3d16c88d8a65b24cc32129a87c2230d97be3`. Questions: [pinned AUTHOR_QUESTIONS.md](https://github.com/thinkthoughts/Bounded-Failure-Window/blob/90ef2f2141191f58ebb2ef0e42959b0cc1fe1e2d/rlt-kf-002/AUTHOR_QUESTIONS.md).

| Question | Author-confirmed reading |
|---|---|
| 1. Positivity | λ, Σ, v, τ > 0. Holder acknowledges v > 0 was assumed but omitted; −4Σv is negative only with v > 0 under Σ > 0. Record the scope phrase alongside G ≥ 0 and Π > 0 for the journal revision. |
| 2. Positive root | Rationalized expression intentionally includes A = 0 at τ = 1/λ, where P = Σv/(Σ + λv); the textbook expression is 0/0. |
| 3. Unimodality | Strict increase and decrease on the registered respective intervals and unique maximum accepted. |
| 4. Log symmetry | Reciprocal transformation and log-symmetric reading accepted. |
| 5. Asymptotics | Both ratio limits are 1; ordinary limits are weaker. |
| 6. Window | Strict failure set and positive threshold; empty at P_max because the inequality is strict. |
| 7. Counterexample 6.11 | Agrees with the matched-variance scope; cited comparisons are outside this formal result. |
| 8. Model boundary | Differenced-observation intensities, the Riccati covariance interpretation and optimality over all estimators are premises; the step from the printed Riccati equation to the quadratic and subsequent algebra are proved in the registered scope. |
| 9. Derived remark | Author welcomes both remarks after Counterexample 6.11 in the next revision and offers credit. The below-floor statement applies only to the optimal filter, not the relay. Author supplied an additional Gaussian-process argument for single-observation optimality at τ = 1/λ and invites registration as proved. See [separate follow-up note](MATCHED_VARIANCE_REMARK.md). |
| 10. Task 10.6 | Replace the finite-point lower-bound wording with an approximation; the asymptote is at least 4·10⁻⁶, while the demonstrated finite value is 3.999992·10⁻⁶. Holder reports Task 19 H-10.6 already passed the corrected re-check; frozen preregistration stays unchanged and he plans a dated erratum in RESULTS_t10. This later upstream correction is author-reported, not independently rechecked here. |

All ten readings accepted. K2-R09 is an author-reading PASS, not a machine semantic check. The broader Gaussian-process remark is not part of the sealed 002 proof inventory or acceptance. K2-R10 and K2-R11 remain unresolved. No physical validation or stochastic derivation is claimed.

Agreed next formalization: Lemma 7.6a.

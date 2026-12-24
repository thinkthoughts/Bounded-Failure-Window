# RLT-KF-001D correspondence register: Proposition 3.1

Source: Holder, J. (2026), [10.5281/zenodo.23755886](https://doi.org/10.5281/zenodo.23755886), version 1.1, PDF p. 24 (printed 14). Model and premises M1 to M7: [`MODEL_CORRESPONDENCE.md`](MODEL_CORRESPONDENCE.md). Statements on one page: [`lean/ChallengeD.lean`](lean/ChallengeD.lean). This register is the implementer's reading and is open to John Holder's.

PROVED: accepted by Lean's kernel from `propext`, `Classical.choice`, `Quot.sound`, under the hypotheses the theorem states. **T** printed, **D** derived here. a = λ + G, D = G²/Π + 2Σ.

## 1. Proposition 3.1, part by part

| Printed | Lean (`RLT.KF001D`) | Status in 001 | Status now |
|---|---|---|---|
| "exactly the error equation of a constant-gain filter for a hidden Ornstein–Uhlenbeck state" | `error_equation`, `error_equation_printed` | premise | PROVED |
| x is an Ornstein–Uhlenbeck process with rate λ + G and intensity G²/Π + 2Σ | `driving_errorNoise`, `law_solution` | premise | PROVED (law at each time; noise covariance) |
| its stationary variance is D/(2(λ+G)) | `stationary_exists`, `stationary_unique` | premise | PROVED |
| which is the formula [Σ + G²/(2Π)]/(λ + G) | `half_ratio_eq_variance`, `proposition_3_1`, `stationary_variance` | checked outside Lean | PROVED |
| uncorrected: F = Σ/λ | `uncorrected_floor` | definition | PROVED |
| limit F as Π → 0 if G → 0 and G²/Π → 0 | `tendsto_variance_floor` | registered, unformalized | PROVED |
| limit H = Σ/(λ + G∞) < F as Π → ∞ | `tendsto_variance_high` | registered, unformalized | PROVED |

## 2. All rows

| Row | Statement | Lean | Src | Premises used |
|---|---|---|---|---|
| KD-W1, W2 | the mild formula is the one continuous solution of the integral equation, for every real a | `mild_isSol`, `IsSol.eq_mild` | D | a continuous driving path |
| KD-W3 | the filter output at t uses the integrated observation on [0, t] only | `filter_causal` | D | continuous paths |
| KD-E1, E2 | error equation; printed signs with −W_p | `error_equation`, `error_equation_printed` | T | M4; M5 in E2 |
| KD-N1 | covariance (g² + c² + 2ρgc)·min(s,t) | `driving_of_cross` | D | cross-covariance ρ·min(s,t) |
| KD-N2 | D·min(s,t) | `driving_errorNoise` | T | M5 |
| KD-V1 | mean e^{−at}𝔼x₀ | `mean_solution` | D | x₀ integrable |
| KD-V2 | variance e^{−2at}Var x₀ + D(1 − e^{−2at})/(2a) | `variance_solution`, `error_variance` | D | a ≠ 0, x₀ ∈ L² uncorrelated with the noise; for the filter M5, M6 |
| KD-V3 | mean → 0, variance → D/(2a); e^{−at} contraction | `tendsto_mean`, `tendsto_variance`, `IsSol.sub_eq`, `tendsto_error_variance` | D | a > 0 |
| KD-L1 | law of x(t) | `law_solution` | T | M5, M6; no moment |
| KD-S1, S2 | N(0, D/(2a)) is kept, and is the only law kept | `stationary_exists`, `stationary_unique` | T | M3, M5, M6; no moment |
| KD-S3 | convergence in distribution from every initial law | `tendsto_law` | D | as S2 |
| KD-F1, F2 | the printed formula; **Proposition 3.1** | `half_ratio_eq_variance`; `proposition_3_1`, `stationary_variance` | T | M1, M2, M4 to M7 |
| KD-F3 to F5 | floor and the two limits | `uncorrected_floor`, `tendsto_variance_floor`, `tendsto_variance_high` | T | as printed |
| KD-F6 | = F·𝒱(ν, q); at G⋆ = σ⋆² | `stationary_variance_normal_form`, `stationary_variance_gStar` | D | as F2 |
| KD-X1 | a Brownian motion with continuous paths exists | `exists_brownian` | D | none |
| KD-X2 | the model exists for all parameters and all initial laws | `exists_relay` | D | none |

All rows PROVED.

## 3. The variance of 001 is the variance of the relay

`proposition_3_1` and `stationary_variance` are written with `RLT.KF001.variance`, the definition of the accepted 001B package, **imported and never copied**; 001C imports the same one. So every accepted theorem about that expression (Normal Form, floor crossing, derivatives, optimal envelope) now speaks about the stationary error variance of the filter in the model file. KD-F6 states two instances. That G⋆ is the Kalman–Bucy gain, and that the filter is optimal, stay outside.

## 4. What each premise does

| Premise | If removed or altered |
|---|---|
| M5, independent noises | NC-D01: the same Brownian motion in both places gives variance 0 against the formula's 1/2. In general the variance is (G²/Π + 2Σ − 2ρG√(2Σ/Π))/(2a) for correlation ρ (KD-N1 with g = G/√Π, c = −√(2Σ)) |
| M3, stability | NC-D04: for a ≤ 0 and D > 0 no law on ℝ is stationary |
| M6, initial value | NC-D06: x₀ = W(1) breaks the finite-time variance |
| M7, stationarity | NC-D05: at a finite time the variance depends on the initial variance |
| white noise as increments | NC-D07: it has no value at a time, in mean square. NC-D08: an ordinary noise with bounded second moment has too small an integral |
| factor two, G², 1/Π | NC-D02, NC-D03 |

## 5. KF-R09

"Proposition 3.1 as a statement about the stochastic relay." By the rule fixed before the proofs (REGISTRATION.md section 4): **PROVED**, for the model of MODEL_CORRESPONDENCE.md, under premises M1 to M7. No stationary variance, solution formula, error covariance or existence of the noise is assumed. The sealed 001 matrices keep UNRESOLVED until an RLT-RV reconciliation.

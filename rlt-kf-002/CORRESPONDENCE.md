# RLT-KF-002 correspondence register: correlation time at matched variance

Source: Holder, J. (2026), [10.5281/zenodo.23755886](https://doi.org/10.5281/zenodo.23755886), CC BY 4.0. Registered text: `thesis/Thesis_Draft_full.md` at `99ff3d16c88d8a65b24cc32129a87c2230d97be3`. Passages and digests: [`sources/sources.json`](sources/sources.json). Registration made before the proofs: [`REGISTRATION.md`](REGISTRATION.md).

Layers, as in 001A/B and 001C: written expression, convention, checked mathematical relationship, physical correspondence.

## 1. Conventions

| Printed | Lean | Remark |
|---|---|---|
| R² | the real variable `r` | R⁴ is `r ^ 2`; R² > 0 is the hypothesis `0 < r` (section 2.1, C3) |
| "failure set" | `{tau \| 0 < tau ∧ r < errP …}` | strict, on the open domain (0, ∞) (C1, C3) |
| "window" | `∃ a b, 0 < a ∧ a < b ∧ S = Ioo a b` | one component, bounded away from both ends: class (0, 0, 1) of C5 |
| "Empty" | `∅` | class (0, 0, 0) |
| "unimodal in τ, with its maximum at" | strictly increasing on (0, 1/λ], strictly decreasing on [1/λ, ∞), and P(τ) = P_max only at 1/λ | |
| "symmetric in log τ about τ = 1/λ" | P(e^(−log λ + s)) = P(e^(−log λ − s)) for every real s | |
| "f ~ g as τ → a" | f/g → 1 (`Tendsto`), and again as `Asymptotics.IsEquivalent` | τ → 0 is `𝓝[>] 0`, τ → ∞ is `atTop` |
| division | Lean reads a/0 as 0 | no divisor vanishes on the registered domains; NC-T05 and NC-T10 depend on the convention |

Worked example, λ = Σ = v = 1: B = 8, C = 4, P_max = 1/2. At τ = 4, A = 9/4 and P = 8/(8 + √100) = 4/9. With R² = 4/9, A_R = (4 − 32/9)/(16/81) = 9/4 and τ∓ = (17/4 ∓ 15/4)/2 = 1/4, 4, whose product is 1.

## 2. Assumptions

| ID | Assumption | Source | If removed |
|---|---|---|---|
| H-λ, H-Σ | λ > 0, Σ > 0 | standing assumptions, confirmed by the author (001C reading, item 8) | NC-T09 (λ < 0) |
| H-v | v > 0 | **not printed**; v is "the noise variance" | NC-T08 (C = 0) |
| H-τ | τ > 0 | section 2.1, C1 | NC-T10 † |
| H-r | R² > 0 | section 2.1, C3 | NC-T27 |
| H-abc | A ≥ 0, B > 0, C > 0 in the general root statements | proof, line 950 | NC-T07, NC-T08 |

† depends on a/0 = 0.

Some theorems need less than the table states: the reciprocal and logarithmic symmetry use λ > 0 only, for every real Σ and v.

## 3. Checked relationships

**T** printed in the thesis or its proof, **D** derived here. PROVED: accepted by Lean's kernel from `propext`, `Classical.choice`, `Quot.sound`, under the hypotheses the theorem states.

| Row | Passage | Statement | Lean (`RLT.KF002`) | Src | Status |
|---|---|---|---|---|---|
| KT-Q1 | S-6.4-RIC, S-6.10-PF | the printed Riccati equation with R_v = 2Σ + 2v/τ, h = 1/τ − λ holds for P iff AP² + BP − C = 0 | `riccati_iff_quadratic` | T | PROVED (algebra) |
| **KT-R1** | S-6.10-ROOT, S-6.10-PF | exactly one positive root, equal to 2C/(B + √(B² + 4AC)) | `rootP_pos`, `rootP_quadratic`, `posRoot_iff`, `existsUnique_posRoot` | T | PROVED |
| KT-R2 | S-6.10-ROOT | the same at the registered coefficients | `errP_pos`, `errP_quadratic`, `errP_iff`, `existsUnique_errP` | T | PROVED |
| KT-R3 | S-6.10-ROOT | A = 0: P = C/B, and A(τ) = 0 iff τ = 1/λ | `rootP_zero`, `coefA_eq_zero_iff` | T | PROVED |
| | | A > 0: P = (−B + √(B² + 4AC))/(2A) | `rootP_eq_textbook` | D | PROVED |
| KT-M1 | S-6.10-1 | P strictly decreasing in A ≥ 0 | `rootP_strictAntiOn` | T | PROVED |
| KT-U1 | S-6.10-PF ("the shape of A") | A strictly decreasing on (0, 1/λ], strictly increasing on [1/λ, ∞) | `coefA_strictAntiOn`, `coefA_strictMonoOn` | T | PROVED |
| **KT-U2** | S-6.10-1 | P strictly increasing on (0, 1/λ], strictly decreasing on [1/λ, ∞) | `errP_strictMonoOn`, `errP_strictAntiOn` | T | PROVED |
| KT-U3 | S-6.10-1 | P ≤ P_max, equality iff τ = 1/λ | `errP_le_peakP`, `errP_eq_peakP_iff` | T | PROVED |
| **KT-P1** | S-6.10-1 | P(1/λ) = Σv/(Σ + λv) | `errP_inv` | T | PROVED |
| KT-P2 | | P_max = Fv/(F + v), F = Σ/λ; P_max < F; P_max < v | `peakP_eq_floor_form`, `peakP_lt_floor`, `peakP_lt_noise` | D | PROVED |
| KT-S1 | S-6.10-2 | A and P unchanged under τ ↦ 1/(λ²τ) | `coefA_reciprocal`, `errP_reciprocal` | T | PROVED |
| KT-S2 | S-6.10-2 | symmetry in log τ | `errP_log_symm` | T | PROVED |
| KT-S3 | | P(τ₁) = P(τ₂) iff τ₁ = τ₂ or τ₁τ₂ = 1/λ² | `errP_eq_errP_iff` | D | PROVED |
| **KT-A1** | S-6.10-3 | P/(2√(Σvτ)) → 1 (τ → 0⁺); P/((2/λ)√(Σv/τ)) → 1 (τ → ∞) | `tendsto_ratio_zero`, `tendsto_ratio_atTop` | T | PROVED |
| KT-A2 | S-6.10-3 | the same as `IsEquivalent` | `isEquivalent_zero`, `isEquivalent_atTop` | T | PROVED |
| KT-A3 | | ordinary limits P → 0 at both ends (weaker: NC-T19) | `tendsto_errP_zero`, `tendsto_errP_atTop` | D | PROVED |
| KT-W1 | | A_R > 0 iff R² < P_max | `thrA_pos_iff` | D | PROVED |
| KT-W2 | S-6.10-4 | 0 < τ₋ < 1/λ < τ₊ | `tau_order` | T / D | PROVED |
| KT-W3 | S-6.10-4 | τ₋τ₊ = 1/λ² | `tau_mul` | T | PROVED |
| KT-W4 | S-6.10-4, S-6.10-PF | τ∓ are the two roots of λ²τ² − (2λ + A_R)τ + 1, and P(τ∓) = R² | `tau_quadratic_iff`, `errP_boundary` | T | PROVED |
| **KT-W5** | S-6.10-4 | failure set = (τ₋, τ₊) for 0 < R² < P_max | `failureSet_eq_Ioo` | T | PROVED |
| **KT-E1** | S-6.10-4 | failure set empty for R² ≥ P_max, and only then | `failureSet_eq_empty`, `failureSet_eq_empty_iff` | T / D | PROVED |
| **KT-X1** | S-6.11, S-1.5-ROW | a window for every 0 < R² < P_max; "never a window" is false | `failureSet_isWindow`, `not_never_window` | T | PROVED |
| KT-X2 | | λ = Σ = v = 1, R² = 4/9: the failure set is (1/4, 4) | `failureSet_example` | D | PROVED |
| KT-X3 | | for R² > 0, a window iff R² < P_max | `failureSet_isWindow_iff` | D | PROVED |
| KT-X4 | | empty for every R² ≥ F | `failureSet_floor_empty` | D | PROVED |

46 registered statements. [`lean/ChallengeT.lean`](lean/ChallengeT.lean) states them admitted; it is extracted mechanically from the statement lines of `MatchedVariance.lean`, so the statement check shows that the kernel accepted exactly those statements. **That they are what the thesis says is the reading in this table**, written by the party that wrote the proofs and put to the author in [`AUTHOR_QUESTIONS.md`](AUTHOR_QUESTIONS.md).

### Proposition 6.10 and Counterexample 6.11, part by part

| Part | Status |
|---|---|
| "is the positive root of" the quadratic, as algebra: existence, uniqueness, closed form | PROVED |
| the quadratic follows from the printed Riccati equation | PROVED (KT-Q1) |
| items 1 to 4 | PROVED |
| the differenced observation has intensity R_v = 2Σ + 2v/τ and cross-intensity 2Σ | **PREMISE** |
| the steady-state error covariance satisfies the Riccati equation and is its positive root | **PREMISE** |
| that error is optimal over all estimators | **PREMISE** |
| 6.11: the printed P has a window for every 0 < R² < P_max | PROVED |
| 6.11: "the optimal filter" has it | PROVED given the premises above |
| 6.11: the refuted sentence holds along precision (Theorem 3.4) and matched-zero-frequency τ (Theorem 6.6) | cited, outside this registration; along precision, 001C proved σ⋆² strictly decreasing in Π (KF-CK9) |

## 4. Upstream verification, for comparison

| Upstream check | Reaches | Reproduced here |
|---|---|---|
| T10.1 (h) | the identities (quadratic, symmetry, closed form solves the equation, P at A = 0, product) with SymPy on positive symbols | yes, all rows identical |
| T10.6 | three numerical routes to P, one sign change of dP/dτ, classes at seven tolerances, relay, Monte Carlo, on 1,000 sets | yes: same verdict in every part, its recorded FAIL included |
| T13 C2 rows 15, 16 | class sets over 200,000 classifications | yes, recomputed, equal counts |

None of these states uniqueness of the root, strict unimodality, the ratio limits or the window equality for all parameters. Row 15 concerns Proposition 6.12, which is outside this registration; it was reproduced only.

## 5. Physical correspondence

NOT ESTABLISHED, and no evidence for it is offered.

# RLT-KF-004 correspondence register: Theorem 7.6

Source: Holder, J. (2026), [10.5281/zenodo.23755886](https://doi.org/10.5281/zenodo.23755886), version 1.1, PDF pp. 54–56 (printed 44–46). Model: [`REGISTRATION.md`](REGISTRATION.md), section 3. Statements on one page: [`lean/ChallengeH.lean`](lean/ChallengeH.lean). This register is the implementer's reading and is open to John Holder's.

PROVED: accepted by Lean's kernel from `propext`, `Classical.choice`, `Quot.sound`, under the hypotheses the theorem states. **T** printed, **D** derived here. h = S_sS/(S_s + S).

## 1. Conventions

| Printed | Lean (`RLT.KF004`) | Remark |
|---|---|---|
| s, stationary signal with S_s | `IsSignal μ s Ss` | on ℝ, continuous paths, centred Gaussian, covariance ∫cos((t−r)ω)S_s dω/2π |
| η_θ, S_θ, "white components written as constant densities" | `IsNoise μ N S`, `Admissible S` | integrated over intervals; every constant and every integrable density |
| Y_θ | `obs s N` | Y(a,b) = ∫ₐᵇs + N(a,b) |
| independent of s | `Model`, field `indep` | independence of the two **processes** |
| S dω/2π | `spec S` | |
| Y(u ≤ t) | `KF003.obsField Y (Iic ⟨t, t⟩)` | raw σ-field of the intervals that end by t |
| joint law of (s, Y_θ) | `jointLaw` | law on path space, for all times together |
| (i) θ₁ ⪯c θ₂ | `CausalLE L₁ L₂` | with the accepted `KF003.CausalGarbling` |
| (ii) | `∀ᵐ ω, S₂ ω ≤ S₁ ω` | Lebesgue |
| (iii) | `AdditiveLE L₁ L₂` | the added noise is an `IsNoise` family, independent of (s, Y_θ₂) |
| (iv) | `PathLE L₁ L₂` | with the accepted `KF003.Garbling` |
| \|ĝ(ω)\|² | (∫g cos)² + (∫g sin)² | |

## 2. The theorem, arrow by arrow

| Arrow | Lean | Src | Status |
|---|---|---|---|
| (ii) ⇒ (iii), Proposition 7.5(1), noise density S_θ₁ − S_θ₂ | `additive_of_dominates` | T | PROVED |
| (iii) ⇒ (i) | `AdditiveLE.causal` | T | PROVED |
| (i) ⇒ (iv) | `CausalLE.path`, from 003 | T | PROVED |
| (iv) ⇒ (ii) | `dominates_of_path` | T | PROVED |
| (i) ⇒ (ii) through t → ∞ and Lévy's theorem, the printed alternative | `past_error_tendsto`, `dominates_of_causal_levy` | T | PROVED |
| **Theorem 7.6**: the four are equivalent | `theorem_7_6` | T | **PROVED** |

## 3. All other rows

| Row | Statement | Lean | Src | Status |
|---|---|---|---|---|
| KE-G1 | mean-square limits of combinations of a Gaussian family are a Gaussian family | `gaussian_of_near` | D | PROVED |
| KE-G2 | "the two-sided conditional mean is linear" | `exists_comb_le_mse` | T | PROVED |
| KE-H1, H2 | uniqueness of transforms; density of trigonometric families in L²(w dω) | `ae_zero_of_cas`, `dense_cas` | D | PROVED |
| KE-S1 | 𝔼[∫gs·∫fs] = ∫Re(ĝ·conj f̂)S_s dω/2π | `signal_cross_moment` | D | PROVED |
| KE-S2 | error of ∫gs given the whole path of Y_θ is ∫\|ĝ\|²h dω/2π; the same for Σcᵢs(tᵢ) | `smoothing_error_formula`, `smoothing_error_comb`, `Model.mse_eq` | T | PROVED |
| KE-S3 | x ↦ ax/(a+x) strictly increasing; from integral inequalities to S₂ ≤ S₁ a.e. | `hmap_lt`, `ae_le_of_trig` | T, other route | PROVED |
| KE-A1 | a stationary Gaussian noise of every admissible density exists | `exists_noise`, `noise_stationary` | T | PROVED |
| KE-A2 | S_s and S_θ determine the joint process law of (s, Y_θ) | `Model.jointLaw_eq` | T | PROVED |
| KE-C1 | P(θ₂) ≤ P(θ₁) at every t when S_θ₁ ≥ S_θ₂ | `filtering_error_le` | T | PROVED |
| KE-X1, X2, X3 | the Ornstein–Uhlenbeck signal on ℝ, its density, and the whole model exist | `exists_ou`, `ou_transform`, `exists_model` | D | PROVED |
| KE-B1 | the stationary hidden state of 001D has the process law of this signal on [0, ∞) | `hidden_cov`, `hidden_law` | D | PROVED |
| KE-B2 | Π^{−1/2}·(Brownian increments) are noise of constant density 1/Π | `brownian_is_white` | D | PROVED |
| KE-B3 | precision sweep: ordered iff Π₁ ≤ Π₂ | `precision_ordered` | T, 7.7(a) | PROVED |

## 4. What is reused

| Accepted declaration | Use |
|---|---|
| `KF003.mse`, `sig`, `path`, `obsField`, `Garbling`, `CausalGarbling` | definitions of errors, σ-fields and garblings |
| `KF003.lemma76a_transferred`, `mse_eq_of_law`, `causal_transferred`, `CausalGarbling.toGarbling` | arrows C, D, E |
| `KF003.mse_le_of_measurable`, `mse_antitone`, `mse_pythagoras`, `sig_restrict`, `obsField_univ` | KE-S2, KE-5, KE-C1 |
| `KF001D.exists_brownian`, `gaussian_of_tendsto`, `brownian_cov` | KE-X1, KE-G1, KE-B2 |
| `KF001D.IsSol`, `ae_eq_mild`, `integral_mul_noisePart`, `stationary_exists` | KE-B1 |

All are imported; nothing is copied.

## 5. What each hypothesis does

| Hypothesis | If removed or altered |
|---|---|
| S_s > 0 a.e. | NC-E01: with s = 0 any two noises are ordered by (iv). Used in (iv) ⇒ (ii) only |
| U independent of (s, Y_θ₂) | NC-E02: with U = Y_θ₁ every observation is "manufactured" from every other |
| equality of joint **process** laws | NC-E03: equal laws of (s(t), Y(0,1)) at every t, and no ordering |
| S₁ ≥ S₂ at almost every ω | NC-E04: for the matched-variance pair, ordered at ω = 0 and equal in total power, neither ordering holds |
| the formula for h | NC-E05 |
| S_θ₁ − S_θ₂ ≥ 0 | NC-E07: a negative density belongs to no noise |

## 6. Marginal and process laws

001D established the law of the error at one time. Theorem 7.6 needs joint process laws, and they are proved here: uniqueness from covariances (KE-A2), the law of the hidden state as a process (KE-B1), Brownian increments as noise (KE-B2).

## 7. Unverified premises

That a physical signal, sensor or sweep follows this model; optimality of the Kalman–Bucy gain (Proposition 3.5), which enters nowhere here.

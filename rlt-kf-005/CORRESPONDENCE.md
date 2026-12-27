# RLT-KF-005 correspondence register: Proposition 7.5(2)

Source: Holder, J. (2026), [10.5281/zenodo.23755886](https://doi.org/10.5281/zenodo.23755886), version 1.1, PDF p. 55 (printed 45). Reading: [`REGISTRATION.md`](REGISTRATION.md), section 3. Statements on one page: [`lean/ChallengeI.lean`](lean/ChallengeI.lean). This register is the implementer's reading and is open to John Holder's.

PROVED: accepted by Lean's kernel from `propext`, `Classical.choice`, `Quot.sound`, under the hypotheses the theorem states. **T** printed, **D** derived here.

## 1. Conventions

| Printed | Lean (`RLT.KF005`; the model from `RLT.KF004`) | Remark |
|---|---|---|
| y_θ = s + η_θ, S_s, S_θ | `Model`, `obs`, accepted in 004 | integrated over intervals |
| S_s > 0 | `∀ᵐ ω, 0 < Ss ω` | almost everywhere, as in Theorem 7.6 |
| h ∗ y_θ₂, h an impulse response | `IsConv P Y₂ h Z`, h a finite signed measure (class **M**) | mean-square integral ∫Y₂(I − u) dh(u) |
| H | `transferOf h`, H(ω) = ∫e^{−iuω}dh(u) | |
| a filter given by H alone | `IsFilter P Y₂ S H Z` (class **T**) | Z(I) has the transform H·1̂_I |
| linear | `LinGarbling`, field `linear` (class **L**) | Z(I) in the closed span of Y₂ |
| h = δ | `h = impulse` in M; Z(I) = Y₂(I) a.s. in T and L | |
| n independent | `Realises`, field `indep` | of the pair (s, Y₂), as processes |
| S_n | `IsNoise P n D` | |
| realises θ₁ | `Realises`, field `law₁` | joint process law of (s, Y′) |

## 2. The proposition, step by step

| Printed step | Statement | Lean | Src | Status |
|---|---|---|---|---|
| "the cross-spectrum of s with Y′ is H·S_s" | 𝔼[s(t)Z(I)] = ∫Re(H 1̂_I e^{−itω})S_s dω/2π | `filter_cross_spectrum` (KI-X1) | T | PROVED |
| "which must equal S_s" | 𝔼[s(t)Y′(I)] = ∫Re(1̂_I e^{−itω})S_s dω/2π | `realised_cross_spectrum` (KI-X2) | T | PROVED |
| "so H ≡ 1" | S_s > 0 a.e. ⇒ H = 1 a.e. | `transfer_eq_one` (KI-H2) | T | PROVED |
| H ≡ 1 gives h = δ | for finite signed measures: H = 1 a.e. ⇔ h = δ | `transfer_one_iff_impulse` (KI-M2), `IsConv.isFilter` (KI-M1) | T | PROVED |
| "matching the spectra of Y′" | S_s + S_θ₁ = \|H\|²(S_s + S_θ₂) + S_n a.e. | `spectral_balance` (KI-B) | T | PROVED |
| S_n = S_θ₁ − S_θ₂ | a.e. | `noise_density` (KI-N1) | T | PROVED |
| ≥ 0 | a.e. | `difference_nonneg` (KI-N2) | T | PROVED |
| **Proposition 7.5(2)** | all three conclusions, h a finite signed measure | `proposition_7_5_2` (KI-P) | T | **PROVED** |

## 3. Conclusion 1 by class of h

| Class | What is proved | Lean |
|---|---|---|
| **M**, finite signed measures: δ, integrable kernels, delays, echoes | **h = δ**, as measures | `proposition_7_5_2` |
| **T**, transfer functions | H = 1 almost everywhere; the operator is the identity. An impulse response is undefined here, and H is fixed up to null sets only (NC-I06) | `transfer_eq_one`, `linear_part_eq` |
| **L**, all linear Z, time-varying ones included | the operator is the identity: Z(I) = Y₂(I) a.s. | `linear_part_eq` |

M ⊂ T is KI-M1, T ⊂ L is `IsFilter.lin`. For impulse responses beyond finite measures, "h = δ" is outside the claim.

## 4. Derived extensions

| Row | Statement | Lean | Status |
|---|---|---|---|
| KI-H1 | H = 1 a.e. on {S_s > 0}, for every S_s | `transfer_eq_one_on` | PROVED |
| KI-I | the identity for class L | `linear_part_eq` | PROVED |
| KI-N3 | n is stationary Gaussian noise of density S_θ₁ − S_θ₂, from independence and the joint laws alone | `noise_law` | PROVED |
| KI-U | a noise family has one density, up to null sets | `density_unique` | PROVED |
| KI-M3 | δ acts as the identity; pathwise convolution integrals belong to class M | `isConv_impulse`, `isConv_of_paths` | PROVED |
| KI-C | the garbling is Y₂ + n up to modification, and causal in the sense of 003 | `garbling_is_causal` | PROVED |
| KI-E | such a garbling exists ⇔ S_θ₁ ≥ S_θ₂ a.e. ("if" is Proposition 7.5(1), from 004) | `convolution_garbling_iff` | PROVED |

## 5. What each hypothesis does

| Hypothesis | Removed or altered |
|---|---|
| S_s > 0 a.e. | NC-I01: s = 0, h = 0 (causal), densities 1 and 2; every conclusion fails. NC-I02: signal in the band [−1, 1]; H = 1 there and 0 outside; S_n = 1 outside the band while S_θ₁ − S_θ₂ = 0 |
| n independent of s | NC-I03: h = 0, n = Y₂. This independence gives H = 1 |
| n independent of Y₂ | NC-I04: h = δ, n = −2N₂, independent of s; S_n = 4 in place of 0. This independence gives S_n |
| **joint** law of (s, Y′) | NC-I05: h = −δ, n = 0; s and Y′ have the right laws one by one |
| "almost everywhere" for H | NC-I06: H(0) = 2 gives the same operator |
| order of the difference | NC-I07: densities 2 and 1 |
| **h causal** | **used nowhere** in the proof; causality follows (KI-C) |
| **h time-invariant** | needed to speak of H; linearity suffices for the conclusion (KI-I) |

PC-I is a strict instance: densities 2 and 1, h = δ, S_n = 1.

## 6. What is reused

| Accepted | Use |
|---|---|
| 004: `IsSignal`, `IsNoise`, `Model`, `obs`, `jointLaw`, `spec`, `Admissible`, `Near`, `Sym`, `spanCos`, `spanSin`, `spanCas` | the model and the statements |
| 004: `ae_zero_of_cas`, `dense_cas`, symbol calculus, `integral_hartley`, `Model.joint_cov`, `fubini_mul` | KI-X1 to KI-P |
| 004: `dominates_of_path` | KI-N3 and "only if" in KI-E, nowhere else |
| 004: `additive_of_dominates` | "if" in KI-E, PC-I |
| 004: `exists_noise`, `exists_ou`, `exists_model`, `Model.add_noise`, `Model.jointLaw_eq` | controls |
| 003: `path`, `obsField`, `CausalGarbling` | independence, KI-C |
| 001D: Brownian motion with continuous paths, through 004 | the signals in the controls |

All are imported; nothing is copied. `theorem_7_6` is used nowhere, checked by following the dependencies of every registered theorem.

## 7. Remaining premises

That a physical signal, sensor or channel follows the model. Mathematically: the hypotheses named in the theorem, and class M as the meaning of "impulse response".

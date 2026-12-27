# RLT-KF-005 registration: Proposition 7.5(2), uniqueness of linear time-invariant garbling

27 December 2026. Requested by Dan Hawkley. Committed before any proof.

- Branch `rlt-kf-005`, from the accepted baseline `6275799081a47c16311564e3f70a25031fc807de`.
- Source: Holder, J. (2026), [10.5281/zenodo.23755886](https://doi.org/10.5281/zenodo.23755886), v1.1, CC BY 4.0: `thesis/Holder_2026_Shape_Classification_of_Failure-Sets.pdf` at `99ff3d16`, SHA-256 `d5e9e884…ca45ea`, PDF page 55 (printed 45). Digests and passages: [`sources/sources.json`](sources/sources.json).
- Author readings used: `rlt-kf-004/AUTHOR_READING.md` (all twelve accepted), with the 003 and 001D readings on which it rests.

## 1. The printed statement

> **Proposition 7.5 (spectral dominance).** Let y_θ = s + η_θ, with η_θ stationary Gaussian, independent of s, with spectral density S_θ (white components written as constant densities).
> 2\. Suppose S_s > 0. If Y′ = h ∗ y_θ₂ + n, with h causal and linear time-invariant and n independent, realises θ₁, then h = δ and S_n = S_θ₁ − S_θ₂ ≥ 0.

Printed proof: the cross-spectrum of s with Y′ is H·S_s, which must equal S_s, so H ≡ 1. Matching the spectra of Y′ then gives S_n.

| Printed element | Kind |
|---|---|
| y_θ = s + η_θ, spectral densities, independence of s and η_θ | hypothesis (the 004 model) |
| S_s > 0 | hypothesis; read "almost everywhere", as printed in Theorem 7.6 |
| h causal, linear, time-invariant | hypothesis; the class of h is left open in print |
| n independent | hypothesis; of what is left open in print |
| Y′ realises θ₁ | hypothesis; read as equality of joint process laws of (s, Y′) and (s, y_θ₁), Definition 7.1 |
| H ≡ 1 | step of the proof |
| h = δ | conclusion 1 |
| S_n = S_θ₁ − S_θ₂ | conclusion 2 |
| S_n ≥ 0 | conclusion 3 |

## 2. Dependencies

| Used | From | Role |
|---|---|---|
| `IsSignal`, `IsNoise`, `Model`, `obs`, `jointLaw`, `spec`, `Admissible`, `Sym`, `Near`, `spanCos`, `spanSin`, `spanCas` | 004 | model, interval transforms, symbols of functionals |
| `ae_zero_of_cas` (KE-H1) | 004 | uniqueness of transforms |
| symbol calculus (KE-S1), `Model.jointLaw_eq` (KE-A2), `exists_noise`, `exists_ou`, `exists_model` | 004 | moments, laws, existence |
| `additive_of_dominates` (Proposition 7.5(1)) | 004 | converse direction only |
| `KF003.path`, `sig`, `obsField`, `CausalGarbling` | 003 | σ-fields, garbling |
| 001D | through 004 | Brownian motion behind the Ornstein–Uhlenbeck signal |

All are imported by path and never copied. `theorem_7_6` is available and is **not** used for conclusions 1 to 3, which follow the printed argument.

## 3. Reading, fixed in advance

The observation is integrated over intervals I, as accepted; 1̂_I(ω) = ∫_I e^{iuω}du. Densities, joint laws, signal and noise are those of 004. (s, Y₂) stands on any probability space and has the joint law of θ₂. n is a family indexed by intervals, independent **as a process of the pair (s, Y₂)**. "Realises θ₁" is equality of the joint process law of (s, Y′) with that of θ₁.

### Operator classes

| Class | Definition | What "impulse response" means |
|---|---|---|
| **M** (measures) | h a finite signed measure on ℝ; (h ∗ Y)(I) = ∫Y(I − u) dh(u), the integral taken in mean square: 𝔼[A·(h ∗ Y)(I)] = ∫𝔼[A·Y(I − u)] dh(u) for every square-integrable A. Contains δ, every integrable kernel, delays and echoes | h itself |
| **T** (transfer functions) | H : ℝ → ℂ measurable, H(−ω) = conj H(ω); Z(I) is the functional of Y₂ with symbol H·1̂_I, square-integrable for S_s + S_θ₂ | none in general; the operator determines H only up to null sets |
| **L** (linear) | Z(I) in the mean-square closed linear span of Y₂, for each I; no time invariance | none |

M ⊂ T ⊂ L, with H(ω) = ∫e^{−iuω}dh(u) in M. The mean-square integral is needed because the model gives the noise no path regularity in I.

**Transfer function and impulse response.** H = 1 almost everywhere is a statement about T. h = δ is a statement about M; it needs the further facts that the transform of a finite measure is continuous, and that it determines the measure. In T the corresponding conclusion is that the *operator* is the identity: Z(I) = Y₂(I) almost surely for every I. The registered reading of "h = δ" is: equality of measures in M, identity of operators in T and L.

**Causality.** h causal means h carried by [0, ∞). The printed argument does not use it. The theorems are stated without it, hence hold for causal h in particular.

## 4. Targets

**T** printed; **D** derived here. H is the transfer function, D the density of n.

| ID | Statement | Src |
|---|---|---|
| KI-X1 | cross-spectrum: 𝔼[s(t)Z(I)] = ∫Re(H 1̂_I e^{−itω}) S_s dω/2π for a filter of class T | T |
| KI-X2 | realisation: 𝔼[s(t)Y′(I)] = ∫Re(1̂_I e^{−itω}) S_s dω/2π | T |
| KI-H1 | H = 1 almost everywhere on {S_s > 0}, with no positivity assumed | D (local form) |
| **KI-H2** | S_s > 0 a.e.: H = 1 almost everywhere | T |
| **KI-I** | S_s > 0 a.e.: Z(I) = Y₂(I) a.s. for every I, for class L | D (contains T and M) |
| KI-B | spectral balance: S_s + S_θ₁ = \|H\|²(S_s + S_θ₂) + D a.e., for class T, with no positivity assumed | T ("matching the spectra of Y′") |
| **KI-N1** | if n has a density D, then D = S_θ₁ − S_θ₂ a.e. | T |
| **KI-N2** | S_θ₁ − S_θ₂ ≥ 0 a.e. | T |
| KI-N3 | n **is** stationary Gaussian noise with density S_θ₁ − S_θ₂; Gaussianity, stationarity and existence of a density are conclusions | D |
| KI-U | a noise family has only one density, up to null sets | D |
| KI-M1 | class M ⊂ class T, with H(ω) = ∫e^{−iuω}dh(u) | T (meaning of H) |
| KI-M2 | for finite signed measures: H = 1 a.e. iff h = δ | T (step H ≡ 1 ⇒ h = δ) |
| **KI-P** | **Proposition 7.5(2)**, class M: h = δ, D = S_θ₁ − S_θ₂ a.e., and S_θ₁ − S_θ₂ ≥ 0 a.e. | T |
| KI-M3 | δ acts as the identity, and a pathwise convolution integral with jointly measurable, L²-bounded paths is a convolution of class M | D (class M is the intended one) |
| KI-C | the garbling is, up to modification, Y₂ + n, and that is a causal garbling in the sense of 003: causality is a conclusion | D |
| KI-E | for S_s > 0 a.e.: a garbling by convolution plus independent noise exists iff S_θ₁ ≥ S_θ₂ a.e. | T for ⇐ (7.5(1)), D as an equivalence |

## 5. Classification and acceptance, fixed in advance

- **PROVED**: KI-P is a theorem whose hypotheses are the two models, S_s > 0 a.e., membership of h in class M, independence of n from (s, Y₂) and equality of joint laws; KI-H2, KI-I, KI-N1 and KI-N2 are theorems for the classes named; KI-E supplies instances.
- **CONDITIONALLY PROVED**: the same with a further premise, each named.
- **INCOMPLETE**: some bold row is unproved.

The report must state conclusion 1 separately for M ("h = δ"), T ("H = 1 a.e.; the operator is the identity") and L. "h = δ" for impulse responses outside M (tempered distributions whose action on Y₂ is defined otherwise) is **outside** the claim.

Accepted on the developer side when: every row is proved with the axioms `propext`, `Classical.choice`, `Quot.sound` only; every control behaves as registered; `leanchecker` passes on every module; OxiLean and Nanoda verify every exported record and agree; the statement comparison of section 8 finds every registered statement identical; earlier work is unchanged and every published manifest verifies. Acceptance itself is Dan Hawkley's independent VPS run.

## 6. Premises that remain

That a physical signal, sensor or channel follows the model. Within the mathematics: none beyond the hypotheses above.

## 7. Controls, registered before the proofs

| ID | Hypothesis lost | Witness | What survives |
|---|---|---|---|
| NC-I01 | S_s > 0, entirely | s = 0, h = 0 (causal), densities S_θ₁ = 1 and S_θ₂ = 2: all other hypotheses hold, H = 0, and S_θ₁ ≥ S_θ₂ fails | nothing |
| NC-I02 | S_s > 0, on a band only | a nonzero signal whose density vanishes outside [−1, 1]; S_θ₁ = S_θ₂ = 1; H = 1 on [−1, 1] and 0 outside; D = 1 outside [−1, 1] and 0 inside | H = 1 on {S_s > 0} |
| NC-I03 | n independent of s | h = 0, n = Y₂ | |
| NC-I04 | n independent of Y₂, while independent of s | h = δ, n = −2N₂: Y′ = ∫s − N₂ has the law of θ₂; D = 4S_θ₂ in place of 0 | H = 1 |
| NC-I05 | joint law, replaced by the separate laws of s and of Y′ | h = −δ, n = 0, S_θ₁ = S_θ₂ | \|H\| = 1 |
| NC-I06 | "almost everywhere", replaced by "everywhere" | H changed at one frequency gives the same operator | H = 1 a.e. |
| NC-I07 | order of the difference: D = S_θ₂ − S_θ₁ | densities 2 and 1 | |

Positive control PC-I: a strict instance, densities 2 and 1 over an Ornstein–Uhlenbeck signal, h = δ, D = 1.

Scripts that must fail: FS01 a true target with a failing script; FS02 KI-H2 with nonnegativity offered for positivity; FS03 KI-P with independence of s alone offered for independence of (s, Y₂); AX01 `sorry`; AX02 a new axiom.

## 8. Verification plan

1. Lean 4.37.0, Mathlib `b19a33db`, accepted packages 001A/B, 001C, 001D, 003 and 004 by path; axiom audit; `leanchecker`, one module per process; admitted challenge file, statement comparison, a wrong challenge.
2. Independent computation (Python 3.10 standard library, no shared code): exact rational linear algebra on cyclic time for classes M, T and L, with the dimension of the solution set against the number of zeros of S_s; continuous-time cross-covariances against closed forms for h = aδ + b·kernel; every control of section 7.
3. Exports replayed by OxiLean 0.1.7 and pinned Nanoda in separate processes.
4. Developer reproduction from a clean clone; evidence sealed with SHA-256 manifests; failed attempts kept. RLT SDK workspace, statement digests and RLT-RV: NOT_RUN, deferred by agreement. Stop at Dan Hawkley's independent VPS acceptance.

Outside: Corollaries 7.3 and 7.4, Theorems 7.8 and 7.9, nonlinear garblings beyond Theorem 7.6, non-Gaussian noise.

## Changes after registration

None at registration.

No target, premise, classification rule or control was removed or weakened.

1. **Statements per row.** The 16 rows are 17 Lean statements; KI-M3 has two halves (`isConv_impulse`, `isConv_of_paths`).
2. **KI-N1 and KI-N2** are proved for class L, which contains T and M. KI-N2 as stated takes a density D of n, like the printed conclusion; KI-N3 gives S_θ₁ ≥ S_θ₂ without it.
3. **What rests on 004's implication (iv) ⇒ (ii).** KI-N3, and through it the "only if" half of KI-E, use `RLT.KF004.dominates_of_path`. KI-X1 to KI-N2, KI-C, KI-U, KI-M1 to KI-M3 and KI-P do not.
4. **KI-N3** writes the density as max(S_θ₁ − S_θ₂, 0), equal to S_θ₁ − S_θ₂ almost everywhere, because a noise density is nonnegative at every point.
5. **KI-M3, second half**, asks for joint measurability in (shift, path) and one mean-square bound for all shifts of an interval.
6. **Independent program.** On cyclic time every frequency has mass and every circulant is both a measure and a transfer function, so classes M and T coincide there. The difference between them is examined with impulses at integer delays, in continuous time (NC-I06), and in Lean (KI-M1, KI-M2).
7. **Lean files.** `Band.lean` was added for NC-I02: it builds a band-limited Gaussian signal with continuous paths, as an Ornstein–Uhlenbeck signal smoothed by 2(1 − cos u)/u².

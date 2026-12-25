# RLT-KF-004 registration: Theorem 7.6, the orderings coincide for Gaussian noise

24 December 2026. Requested by Dan Hawkley. Committed before any proof.

- Branch `rlt-kf-004`, from the accepted baseline `261cabeddfa797a8f4319851a5c82b875e451247`.
- Source: Holder, J. (2026), [10.5281/zenodo.23755886](https://doi.org/10.5281/zenodo.23755886), v1.1, CC BY 4.0: `thesis/Holder_2026_Shape_Classification_of_Failure-Sets.pdf` at `99ff3d16`, SHA-256 `d5e9e884…ca45ea`, PDF pages 54 to 56 (printed 44 to 46). Digests and passages: [`sources/sources.json`](sources/sources.json).
- Author readings used: `rlt-kf-003/AUTHOR_READING.md`, `rlt-kf-001d-stochastic/AUTHOR_READING.md`.

## 1. The printed theorem

Setting (Proposition 7.5): y_θ = s + η_θ, with η_θ stationary Gaussian, independent of s, of spectral density S_θ, "white components written as constant densities"; S_s > 0 almost everywhere. Equivalent are:

| | |
|---|---|
| (i) | θ₁ ⪯c θ₂ by some causal garbling, possibly nonlinear |
| (ii) | S_θ₁ ≥ S_θ₂ almost everywhere |
| (iii) | θ₁ ⪯c θ₂ by adding independent stationary Gaussian noise |
| (iv) | Y_θ₁ is a garbling of Y_θ₂ as whole paths |

## 2. Dependency graph

```
(ii) ──A──▶ (iii) ──B──▶ (i) ──C──▶ (iv) ──D──▶ (ii)          main chain
                          (i) ──E (Lévy, t → ∞)──▶ (ii)       printed alternative
```

| Arrow | Printed argument | Steps | Status before 004 |
|---|---|---|---|
| A | Proposition 7.5(1): add ξ of density S_θ₁ − S_θ₂ | A1 such a ξ exists; A2 it can be put on a space with (s, Y_θ₂), independent of it; A3 (s, Y_θ₂ + ξ) has the **joint process law** of (s, Y_θ₁) | open |
| B | "immediate" | B1 Y_θ₂ + ξ is a causal garbling with U = ξ | open |
| C | a causal garbling is a whole-path garbling | `RLT.KF003.CausalGarbling.toGarbling` | proved in 003 |
| D | smoothing errors, then localisation in frequency | D1 inequality for every f(s) ∈ L² (`RLT.KF003.lemma76a_transferred`, `mse_eq_of_law`: proved in 003); D2 the target is a square-integrable measurable function of s; D3 joint Gaussianity makes the two-sided conditional mean linear; D4 the error is ∫\|ĝ\|² h_θ dω/2π with h_θ = S_sS_θ/(S_s + S_θ); D5 from the inequality for all targets to h_θ₁ ≥ h_θ₂ almost everywhere; D6 x ↦ S_sx/(S_s + x) is strictly increasing | D1 proved, D2 to D6 open |
| E | Lemma 7.6a at each t, then Lévy's upward theorem | E1 inequality at each t (`causal_transferred`: proved in 003); E2 convergence of both errors as t → ∞; E3 then as D | E1 proved, E2 open |

## 3. Model, fixed in advance

All of this is the implementer's reading and goes to John Holder as questions.

- **Signal** s on ℝ: a centred Gaussian process with continuous paths and covariance ∫cos((t − r)ω) S_s(ω) dω/2π; S_s measurable, nonnegative, even, integrable. The printed setting takes s Ornstein–Uhlenbeck, S_s = 2Σ/(λ² + ω²): an instance (KE-X3).
- **Noise** η_θ: integrated over intervals. For a, b the variable N(a, b) stands for ∫ₐᵇη_θ; the family is centred Gaussian with covariance ∫Re(χ̂₁ \overline{χ̂₂}) S_θ dω/2π, χ̂ the transform of the signed indicator. S_θ is measurable, nonnegative, even, with ∫S_θ/(1 + ω²) < ∞. This class holds every constant (white) and every integrable density, and it is closed under the difference in arrow A. (White plus integrable, both nonnegative, is not closed: 1 − ½·1_{[−1,1]}.)
- **Observation**, integrated as John Holder confirmed for 003 and 001D: Y_θ(a, b) = ∫ₐᵇs(u)du + N(a, b), with (s) and (N) independent **as processes**.
- **Causal past at t**: the raw σ-field of all Y(a, b) with a, b ≤ t. On the whole line an integral anchored at 0 would, for t < 0, reveal the stretch from t to 0; increments do not. Intervals carry the preorder of their right ends, so the accepted `KF003.obsField` and `KF003.CausalGarbling` apply unchanged.
- **Orderings** concern joint process laws of (s, Y_θ), as in Definition 7.1: there exist a probability space, s, Y₂, U, Y′ on it with the garbling property, (s, Y₂) with the law of θ₂ and (s, Y′) with the law of θ₁. The space is part of the existence claim: the printed "there are a random element U" needs room for U.
- Raw σ-fields, joint independence of U from (s, Y₂): as accepted.

**Scope note.** The author reading of 001D places coloured noise outside. Theorem 7.6 itself speaks of arbitrary spectral densities S_θ. Here S_θ is general exactly because the printed statement is; the constant-gain relay of 001D stays white, and nothing about filters for coloured noise is derived.

## 4. Targets

**T** printed; **D** derived here. h = S_sS/(S_s + S), with 0/0 = 0.

| ID | Statement | Src | Arrow |
|---|---|---|---|
| KE-G1 | L² limits and finite combinations of a centred Gaussian family form a Gaussian family | D | D3 |
| KE-G2 | for such a family, 𝔼[Z \| σ(Y)] lies in the closed linear span of Y: the infimum of 𝔼(Z − v)² over finite combinations v of Y equals the mean-square error | T ("the two-sided conditional mean is linear") | D3 |
| KE-H1 | uniqueness: c ∈ L¹(ℝ) with vanishing cosine and sine transforms is 0 almost everywhere | D | D4, D5 |
| KE-H2 | density: for w ≥ 0 and φ ∈ L²(w dω), φ ≠ 0 a.e., the functions φ(ω)(cos aω + sin aω) span a dense subspace of L²(w dω) | D | D4, D5 |
| KE-S1 | cross moments of ∫g s and ∫f s are ∫Re(ĝ \overline{f̂}) S_s dω/2π | D | D4 |
| KE-S2 | **smoothing error formula**: for Z = Σcᵢs(tᵢ), and for Z = ∫g(u)s(u)du with g continuous of compact support, the error given the whole path of Y_θ is ∫\|ĝ\|² h_θ dω/2π | T | D4 |
| KE-S3 | from ∫\|p\|²(h₁ − h₂) ≥ 0 for all trigonometric polynomials p to h₁ ≥ h₂ a.e., and to S₁ ≥ S₂ a.e. where S_s > 0 | T, by another route | D5, D6 |
| KE-A1 | for every admissible density a Gaussian noise family exists | T | A1 |
| KE-A2 | the joint process law of (s, Y_θ) is determined by S_s and S_θ | T | A3 |
| KE-1 | (ii) ⇒ (iii), Proposition 7.5(1), with noise density S_θ₁ − S_θ₂ | T | A |
| KE-2 | (iii) ⇒ (i) | T | B |
| KE-3 | (i) ⇒ (iv) | T | C |
| KE-4 | (iv) ⇒ (ii) | T | D |
| KE-5 | (i) ⇒ (ii) through t → ∞: errors given σ(Y(≤ t)) converge to the two-sided error, and the inequality passes to the limit | T | E |
| **KE-T** | **Theorem 7.6**: (i), (ii), (iii), (iv) are equivalent | T | all |
| KE-C1 | if S_θ₁ ≥ S_θ₂ a.e. the filtering errors are ordered at every t: P(θ₂) ≤ P(θ₁) | T (Theorem 7.2 with 7.5(1)) | |
| KE-X1 | an Ornstein–Uhlenbeck signal on ℝ with continuous paths and covariance (Σ/λ)e^{−λ\|t−r\|} exists | D | |
| KE-X2 | that covariance has density 2Σ/(λ² + ω²) | D | |
| KE-X3 | the whole model exists for all λ, Σ > 0 and every admissible S_θ | D | |
| KE-B1 | process level: the stationary hidden state of 001D has two-time covariance (Σ/λ)e^{−λ\|t−r\|}, and the law, as a process on [0, ∞), of the signal of this stage | D | |
| KE-B2 | process level: Π^{−1/2} times the increments of a Brownian motion are a noise family with constant density 1/Π, for intervals in [0, ∞) | D | |
| KE-B3 | precision sweep: for white noises of densities 1/Π₁, 1/Π₂ the four orderings hold iff Π₁ ≤ Π₂ | T (Proposition 7.7(a)) | |

**Marginal and process laws.** 001D proves statements about the law of the error at one time. KE-T needs joint process laws. They enter only through KE-A2, KE-B1 and KE-B2, each proved from covariances of Gaussian families; no one-time law is used in their place.

## 5. Classification rule for Theorem 7.6, fixed in advance

- **PROVED**: KE-T is a theorem whose hypotheses are the model of section 3 and S_s > 0 a.e. only (no hypothesis on conditional means, error formulas, laws of garblings or existence of ξ), **and** KE-X3 is proved, so that it has instances.
- **CONDITIONALLY PROVED**: the same with a further premise; each is named.
- **INCOMPLETE**: some arrow is unproved; the proved arrows are listed.

The classification concerns the mathematical model of section 3. Proposition 3.5 (optimality of the Kalman–Bucy gain) enters no target.

## 6. Infrastructure limits known in advance

The pinned Mathlib has Gaussian processes, independence from vanishing covariance, characteristic functions, almost sure Lévy convergence and Kolmogorov extension. It has **no** spectral representation, no construction of stationary Gaussian processes from a density, no isonormal process, no Wiener filter. These parts are built here, for real densities. Consequences:

- The product σ-field on paths ℝ → ℝ cannot see ∫g(u)s(u)du directly; on continuous paths it equals a limit of Riemann sums, which is measurable. Arrow D therefore uses the targets Σcᵢs(tᵢ), which are functions of s by definition. The formula for the printed target ∫g s is proved as well (KE-S2).
- Arrow D5 is proved by density of trigonometric polynomials in L²(S_s dω) in place of the printed approximate identity at Lebesgue points. The conclusion is the same.

## 7. Controls, registered before the proofs

| ID | Altered statement | Witness |
|---|---|---|
| NC-E01 | KE-4 without S_s > 0 | s = 0: any two noises are ordered by whole-path garbling; densities 1 and 2 |
| NC-E02 | KE-4 without independence of U from (s, Y₂) | U = Y₁ itself |
| NC-E03 | KE-4 with equal one-time marginal laws in place of the joint process law | two noises with equal variance on one interval and different densities |
| NC-E04 | S₁ ≥ S₂ replaced by an inequality at one frequency, or of total weighted power | matched-variance pair 2vτ/(1 + τ²ω²), τ₁ ≠ τ₂ (Proposition 7.7(c)): neither ordering holds |
| NC-E05 | h with the factor S_s + S replaced (S_sS/(S_s + 2S)), or h = S | algebra, S_s = S = 1 |
| NC-E06 | x ↦ S_sx/(S_s + x) strictly increasing for S_s = 0 | constant 0 |
| NC-E07 | the difference S₁ − S₂ used as a noise density when it is negative somewhere | variance of the family would be negative |

Scripts that must fail: FS01 a true target with a failing script; FS02 KE-T without the positivity premise, with the registered proof; FS03 arrow A with the inequality reversed; AX01 `sorry`; AX02 a new axiom.

## 8. Independent computation (Python 3.10 standard library, no code shared)

1. **Exact, cyclic time.** On ℤ/4 the transform has entries ±1, ±i: for a grid of rational spectra compare the error from the normal equations (exact elimination) with Σ\|ĝ\|²h.
2. **Continuous time.** Ornstein–Uhlenbeck signal, white and Ornstein–Uhlenbeck noise: error of s(0) from finely binned integrated observations on a long window against ∫h dω/2π, with convergence as bins shrink; closed form Σ/√(λ² + 2ΣΠ) in the white case.
3. Covariances of KE-X2 and KE-B2 against numerical integrals.
4. **Order**: for dominated pairs the added noise has a positive semidefinite covariance; for the crossing pair a target separates in each direction.
5. Every control of section 7.

Finite computation supports the statements; the proofs establish them.

## 9. Verification plan

Lean 4.37.0, Mathlib `b19a33db`, accepted packages 001A/B, 001C, 001D and 003 by path; axiom audit (`propext`, `Classical.choice`, `Quot.sound` only); `leanchecker`, one module per process; admitted challenge file, statement comparison, a wrong challenge; exports replayed by OxiLean 0.1.7 and pinned Nanoda in separate processes; scripts for Python 3.10 and later; developer reproduction from a clean clone under 3.10.12; evidence sealed with SHA-256 manifests; failed attempts kept. RLT SDK workspace, statement digests and RLT-RV: NOT_RUN, deferred by agreement. Stop at Dan Hawkley's independent VPS acceptance.

Outside: Proposition 7.5(2), Corollaries 7.3 and 7.4, Theorems 7.8 and 7.9, time-varying gains, non-Gaussian noise.

## Changes after registration

None at registration.

No target, premise, classification rule or control was removed or weakened.

1. **Statements per row.** The 22 rows are 28 Lean statements. `noise_stationary` is added to KE-A1: the noise family really is stationary (its joint law is unchanged when all intervals move together).
2. **KE-G2** is stated as an approximation: finite combinations come within every ε > 0 of the mean-square error. The other half of "infimum equals error" is the accepted `RLT.KF003.mse_le_of_measurable`.
3. **KE-S2** has a third, general form (`Model.mse_eq`) for any functional of the signal with a transform; the two registered forms follow from it.
4. **KE-1** names the added density max(S_θ₁ − S_θ₂, 0), equal to S_θ₁ − S_θ₂ almost everywhere under (ii).
5. **Real transforms.** The proofs use cos + sin in place of e^{iω}. For even densities the two give the same integrals (`integral_hartley`); registered statements about the printed formulas are written with cosine and sine transforms, |ĝ|² = (∫g cos)² + (∫g sin)².
6. **Probability spaces** of the two observations in KE-T are of Lean's lowest universe `Type`. Every law on the path spaces has such a realisation.
7. **NC-E02**: Lean uses U = Y₁, the independent program U = s. **NC-E05**: Lean refutes the denominator S_s + 2S; the alternatives h = S and h = S_sS are rejected by the independent program.

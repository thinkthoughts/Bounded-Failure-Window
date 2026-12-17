# RLT-KF-001 correspondence register: Normal Form

Source: Holder, J. (2026), [10.5281/zenodo.23755886](https://doi.org/10.5281/zenodo.23755886), CC BY 4.0. Registered text: `thesis/Thesis_Draft_full.md` at `99ff3d16c88d8a65b24cc32129a87c2230d97be3`, SHA-256 `f8d0b94a…2111d1`. Line ranges and digests of every passage are in [`sources/sources.json`](sources/sources.json); `sources/check_sources.py` checks them. The published PDF (v1.1) was read for sections 3.1 to 3.3 and has the same formulas and statements.

The register follows the four layers of the [RLT research policy](https://github.com/thinkthoughts/rlt/blob/main/POLICY.md): written expression, convention, checked mathematical relationship, physical correspondence.

## 1. Written statements

| ID | Source | Statement as printed |
|---|---|---|
| S-3.1-EQ | lines 306–312 | `\dot x = -(\lambda + G)\,x + G\,\xi_s + \xi_{\mathrm{sim}}`, `\sigma^2 = \frac{\Sigma + G^2/(2\Pi)}{\lambda + G}` |
| S-3.1 | line 314 | **Proposition 3.1 (stationary variance).** "Here ξ_s is white noise of intensity 1/Π and ξ_sim white noise of intensity 2Σ, and the stationary variance is the formula above. If G → 0 and G²/Π → 0 as Π → 0, σ² tends to the floor F = Σ/λ; if G → G∞ ∈ (0, ∞) as Π → ∞, it tends to the high-precision limit H = Σ/(λ + G∞) < F." |
| S-3.2-COORD | lines 320–326 | `\nu = \frac{2F\Pi}{\lambda} = \frac{2\Sigma\Pi}{\lambda^2}`, `q = \frac{G}{F\Pi}` |
| S-3.2 | lines 330–334 | **Theorem 3.2 (normal form).** `\frac{\sigma^2}{F} = \mathcal V(\nu, q) = \frac{1 + \nu q^2/4}{1 + \nu q/2}` |
| S-3.3-ID | lines 348–352 | `\mathcal V(\nu, q) - 1 = \frac{\nu\, q\,(q - 2)}{4 + 2\nu q}` |
| S-3.3 | line 354 | **Corollary 3.3 (excess identity).** "so σ² > F if and only if q > 2, whatever λ, Σ and Π are. […] in dimensional form it reads G > 2FΠ." |

## 2. Definitions, units and conventions

With x in units X and time in units T:

| ID | Symbol | Meaning in the source | Unit | Lean (`RLT.KF001`) |
|---|---|---|---|---|
| | λ | relaxation rate without correction | 1/T | `lam : ℝ` |
| | Σ | half the diffusion intensity (S-CONV) | X²/T | `Sig : ℝ` |
| | Π | observation precision; sensory noise has intensity 1/Π | 1/(X²T) | `Pi : ℝ` |
| | G | gain | 1/T | `G : ℝ` |
| KF-D1 | F | floor, Σ/λ | X² | `floorVar lam Sig := Sig / lam` |
| KF-D2 | σ² | variance formula of S-3.1-EQ | X² | `variance lam Sig Pi G := (Sig + G ^ 2 / (2 * Pi)) / (lam + G)` |
| KF-D3 | ν | 2FΠ/λ | 1 | `nu lam Sig Pi := 2 * floorVar lam Sig * Pi / lam` |
| KF-D4 | q | G/(FΠ) | 1 | `q lam Sig Pi G := G / (floorVar lam Sig * Pi)` |
| KF-D5 | 𝒱 | surface of S-3.2 | 1 | `V n x := (1 + n * x ^ 2 / 4) / (1 + n * x / 2)` |

Units are a reading; Lean's real numbers carry none. Lean reads `a / 0` as 0. On the registered domain every divisor is positive, so the convention plays no part there (it does in control NC-13).

Worked example (the thesis's λ = 1, Σ = 0.01, at Π = G = 1): F = 0.01, ν = 0.02, q = 100, σ² = 0.51/2 = 0.255 and 𝒱 = 51/2 = 25.5 = σ²/F. Here q > 2 and σ² > F.

## 3. Assumptions

| ID | Assumption | Where the source prints it | Use here | If removed |
|---|---|---|---|---|
| A1 | λ > 0 | Theorem 5.1 ("Fix λ, Σ > 0"); implied in chapter 3 by calling F a variance | hypothesis `hl` | NC-12: crossing false at λ = −1 |
| A2 | Σ > 0 | Theorem 5.1 | hypothesis `hS` | F = 0 and q is undefined |
| A3 | Π > 0 | Theorem 5.1 (Π ranges over (0, ∞)) | hypothesis `hP` | NC-13: identity false at Π = 0 under Lean's convention |
| A4 | G ≥ 0 | Theorem 5.1 ("some continuous gain schedule G ≥ 0"); **unprinted in Corollary 3.3** | hypothesis `hG` | **NC-11: crossing false at G = −1/2** |
| A5 | σ² denotes the variance formula | Proposition 3.1 | definition KF-D2 | the link to the stochastic relay is lost |

On the surface itself A1 to A4 become ν > 0 and q ≥ 0. `exists_parameters` (KF-C5) shows that every such pair comes from admissible λ, Σ, Π, G.

**A4 is a reading for the author to confirm.** "Whatever λ, Σ and Π are" is right for positive parameters and leaves the sign of G open. A stationary variance needs only λ + G > 0, which allows −λ < G < 0, and there the formula also exceeds the floor. The exact condition on λ + G > 0 is G < 0 or G > 2FΠ (`Controls.floor_lt_variance_iff_of_den_pos`). With G ≥ 0, as in Theorem 5.1, the corollary holds as printed.

## 4. Checked relationships

| Row | Source | Lean theorem | Status |
|---|---|---|---|
| KF-P1 to P3 | used in S-3.2-PF | `floorVar_pos`, `nu_pos`, `q_nonneg` | PROVED |
| KF-P4 | denominator of S-3.1-EQ, λ + G | `variance_den_pos` | PROVED |
| KF-P5 | denominator of S-3.2, 1 + νq/2 | `V_den_pos` | PROVED |
| KF-P6 | denominator of S-3.3-ID, 4 + 2νq | `excess_den_pos` | PROVED |
| KF-C1 | second form of ν in S-3.2-COORD | `nu_eq` | PROVED |
| KF-C2 to C4 | steps of S-3.2-PF: G = qFΠ, G/λ = νq/2, G²/(2ΠΣ) = νq²/4 | `gain_eq`, `gain_div_lam`, `gain_sq_div` | PROVED |
| KF-C5 | (added) the (ν, q) domain is reached | `exists_parameters` | PROVED |
| **KF-T1** | **S-3.2, Theorem 3.2** | `normal_form`; product form `variance_eq_floor_mul_V` | PROVED |
| **KF-T2** | **S-3.3-ID** | `excess_identity` | PROVED |
| **KF-T3** | S-3.3 on the surface: 𝒱 > 1 ⇔ q > 2 | `one_lt_V_iff` | PROVED |
| **KF-T4** | **S-3.3: σ² > F ⇔ q > 2** | `floor_lt_variance_iff_q` | PROVED |
| **KF-T5**, C6 | S-3.3, dimensional: σ² > F ⇔ G > 2FΠ | `floor_lt_variance_iff_gain`, `two_lt_q_iff` | PROVED |
| KF-B1, B5 | boundary q = 0, G = 0 | `V_zero`, `variance_zero_gain` | PROVED |
| KF-B2, B6 | boundary q = 2, G = 2FΠ | `V_two`, `variance_crossing_gain` | PROVED |
| KF-B3, B7 | equality at the two boundaries and nowhere else | `V_eq_one_iff`, `variance_eq_floor_iff` | PROVED |
| KF-B4 | below the floor exactly for 0 < q < 2 | `V_lt_one_iff` | PROVED |

PROVED means accepted by Lean's kernel from `propext`, `Classical.choice` and `Quot.sound`, under A1 to A4 where the theorem states them, as a relation between the formulas of section 2.

### Proposition 3.1, part by part

| Part | Status |
|---|---|
| The variance formula as an expression | DEFINED (KF-D2) |
| D/(2a) with a = λ + G, D = G²/Π + 2Σ equals the formula | CHECKED outside Lean: `symbolic/partg_independent.py` row P31; upstream T1.1 |
| x is an Ornstein–Uhlenbeck process and its stationary variance is D/(2a) | **PREMISE**, unverified here |
| Limits F (Π → 0) and H (Π → ∞) for a general gain, and H < F | REGISTERED, unformalized. Upstream T1.2 checks them for the Bayesian-weight gain |
| The equation is the error equation of a constant-gain filter | **PREMISE**, unverified here |

## 5. Physical correspondence

NOT ESTABLISHED, and no evidence for it is offered. Nothing here bears on whether a given sensor, filter or organism follows the relay equation.

## 6. Task 14 Part G against the thesis

| Part G | Thesis | Independent row |
|---|---|---|
| G1 | Theorem 3.2 | G1 |
| G2 | the two derivatives in section 3.2 | G2, in the thesis form and the Task 14 form |
| G3 | level-set roots, section 3.6 | G3 |
| G4 | q⋆ and 𝒱⋆ = q⋆, section 3.4 | G4 |
| G5 | G₊, section 3.6 | G5 |
| G6 | P/F along τ, section 3.8 (Corollary 6.5) | G6 |
| none | **Corollary 3.3** | C33, B0, B2 |

Part G has no row for Corollary 3.3 or Proposition 3.1. The thesis claims Part G for Theorem 3.2 only, and Appendix A assigns 3.3 to T1 and T8.1, and 3.1 to T1 and T2. The roadmap sentence that upstream reports Task 14 G for all three results is wider than the source. T1.1 and T1.8 were rerun here too.

## 7. Companion repository (inspected at `000ef97e`, unchanged)

| Object | Place | Note |
|---|---|---|
| KF-D2 | `kfclass/core.py`, `sigma2(G, Pi, lam, sig)`, line 90 | the same expression, in floating point |
| KF-D3 | `applications/correlated_noise.py`, line 61 | ν computed inside another formula |
| KF-D4, D5 | none found | a search for "normal form" and for uses of ν found no function for q or 𝒱(ν, q) |

This is an inspection. Floating-point correspondence belongs to stage 001D.

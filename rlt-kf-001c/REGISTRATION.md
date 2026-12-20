# RLT-KF-001C registration: derivatives and optimal envelope of the Normal Form

Registered **before** any 001C proof was written. Later changes are listed at the end with their reason; nothing above that list is edited after the first commit of this file.

- Evidence baseline: `fe9c1f04d77353424c83ce28f28cf061ddfd6a3f` (accepted 001A/B, branch `rlt-kf-001`).
- Mathematical source: `99ff3d16c88d8a65b24cc32129a87c2230d97be3`, `thesis/Thesis_Draft_full.md` (SHA-256 `f8d0b94a…2111d1`).
- Passages, line ranges and digests: [`sources/sources.json`](sources/sources.json), checked by `sources/check_sources.py`. The 001A/B register (S-3.1 to S-3.3, S-5.1) is inherited unchanged.
- Authorization: John Holder signed off on the 001A/B author reading and authorized the derivatives, the τ relation and Lemma 7.6a in that order. This stage takes the derivatives and the envelope only.

## 1. Source statements

| ID | Passage | As printed |
|---|---|---|
| S-3.2-DERIV | lines 338–344 | ∂𝒱/∂q = ν(νq² + 4q − 4) / (2(νq + 2)²), ∂𝒱/∂ν = q(q − 2) / (νq + 2)² |
| S-3.4-ROOT | lines 372–378 | "At fixed ν, ∂𝒱/∂q vanishes where νq² + 4q − 4 = 0, which has one positive root": q⋆(ν) = 2/(1 + √(1 + ν)), 𝒱⋆(ν) = 𝒱(ν, q⋆) = q⋆(ν) |
| S-3.4-ENV | line 380 | 𝒱⋆ = q⋆ because νq⋆²/4 = 1 − q⋆ at the root, so 𝒱⋆ = (2 − q⋆)/(1 + νq⋆/2) = q⋆; dimensional form G⋆ = σ⋆²Π |
| S-3.5 | lines 382–390 | Riccati 0 = 2Σ − 2λp − Πp²; G⋆ = pΠ = −λ + √(λ² + 2ΣΠ); σ⋆² = p = 2Σ/(λ + √(λ² + 2ΣΠ)); G⋆ minimises σ² over constant gains; σ⋆² decreases strictly from F; G⋆ < FΠ; q⋆ = G⋆/(FΠ), σ⋆²/F = q⋆ |
| S-3.6 | line 392 | Lemma 3.6: at fixed Π, σ² strictly decreasing in G on (0, G⋆), strictly increasing on (G⋆, ∞) |
| S-3.5-PF | line 394 | ∂σ²/∂G = (G² + 2λG − 2ΣΠ)/(2Π(λ + G)²), only positive zero G⋆; σ⋆² → F as Π → 0; q⋆ = 2(√(1 + ν) − 1)/ν |
| S-3.4-CONS | lines 398–402 | 𝒱 strictly decreasing in q below q⋆, strictly increasing above, at every ν; q⋆ < 1; 𝒱⋆ decreases strictly from 1 (ν → 0) to 0 (ν → ∞) |
| S-3.4-NU | line 404 | at constant q, 𝒱 rises with ν when q > 2 and falls when q < 2 |
| S-4.1-SECTION | lines 511–515 | the section equals 1 at q = 0, decreases to 𝒱⋆ = q⋆ at q⋆, increases after, passes 1 at q = 2, grows without bound |
| S-1.2-OPT | line 27 | "The optimal gain never exceeds FΠ (Proposition 3.5)" |
| U-G2, U-G4 | `t14_partG.py` 28–29, 34–38 | Task 14 forms: ∂𝒱/∂q = ν(νq²/4 + q − 1)/(2(1 + νq/2)²), ∂𝒱/∂ν = q(q − 2)/(4(1 + νq/2)²); q⋆ = 2(√(1 + ν) − 1)/ν |

## 2. Definitions

Reused unchanged from `RLT.KF001` (001B): `floorVar`, `variance`, `nu`, `q`, `V`. New, in `RLT.KF001C`:

| ID | Lean | Source |
|---|---|---|
| KF-CD-dq | `dVdq n x := n * (n * x ^ 2 + 4 * x - 4) / (2 * (n * x + 2) ^ 2)` | S-3.2-DERIV |
| KF-CD-dn | `dVdnu n x := x * (x - 2) / (n * x + 2) ^ 2` | S-3.2-DERIV |
| KF-CD-q⋆ | `qStar n := 2 / (1 + Real.sqrt (1 + n))` | S-3.4-ROOT (displayed form) |
| KF-CD-p | `sigStar lam Sig Pi := 2 * Sig / (lam + Real.sqrt (lam ^ 2 + 2 * Sig * Pi))` | S-3.5 |
| KF-CD-G⋆ | `gStar lam Sig Pi := -lam + Real.sqrt (lam ^ 2 + 2 * Sig * Pi)` | S-3.5 |
| KF-CD-dG | `dVardG lam Sig Pi G := (G ^ 2 + 2 * lam * G - 2 * Sig * Pi) / (2 * Pi * (lam + G) ^ 2)` | S-3.5-PF |

"Partial derivative" is read as `HasDerivAt` of the section in one variable with the other fixed (two-sided, as a function on ℝ).

## 3. Domains, assumptions and boundary conditions

| ID | Item | Use |
|---|---|---|
| A1–A4 | λ > 0, Σ > 0, Π > 0, G ≥ 0 (001A/B; A4 confirmed by the author reading) | hypotheses of the dimensional statements |
| D-S | ν > 0, q ≥ 0: the image of A1–A4 (001B `exists_parameters`) | hypotheses of the surface statements |
| D-DER | νq + 2 ≠ 0 | the derivative formulas hold wherever this holds; D-S implies it. The general form is **newly derived** |
| B-q0 | q = 0 is the edge of D-S. 𝒱(ν, ·) is smooth across it (denominator 2), so the two-sided derivative exists there and is −ν/2 < 0: q = 0 is not a stationary point |
| B-ν0 | ν = 0 lies outside D-S. 𝒱(0, q) = 1 for all q, and q⋆(0) = 1. Behaviour at ν → 0 is stated as a limit |
| B-ν∞, B-q∞ | ν → ∞ and q → ∞ are stated as limits |
| B-q2 | q = 2: the ν-derivative vanishes (001B: 𝒱 = 1 there for every ν) |
| B-den | νq + 2 = 0 cannot occur on D-S; with q < 0 it can, and there Lean reads a/0 as 0. Controls that depend on that convention are marked |

Separately registered scope considerations, **reported by John Holder from an external audit that was not available here and was not reviewed**:

| ID | Consideration | Bearing on this stage |
|---|---|---|
| E-ORTH | the sensory noise ξ_s and the process noise ξ_sim must be orthogonal (uncorrelated) | a hypothesis of Proposition 3.1's derivation. Every 001C statement is about the printed formula, so it is untouched; it does bound how far the formula, and with it every result here, applies to a relay |
| E-POS | Σ and λ must be strictly positive | coincides with A1, A2, which every dimensional theorem here states. Controls NC-C18 (Σ = 0) and NC-C19 (λ < 0) show the dimensional bridge fails without them |

## 4. Targets

Source column: **T** = printed in the thesis; **D** = newly derived here (domain extension, sign lemma, or a statement the thesis implies but does not print).

| ID | Statement (on D-S unless stated) | Src |
|---|---|---|
| KF-CD1 | `HasDerivAt (V n ·) (dVdq n x) x` | T |
| KF-CD1g | the same under D-DER only | D |
| KF-CD2 | `HasDerivAt (V · x) (dVdnu n x) n` | T |
| KF-CD2g | the same under D-DER only | D |
| KF-CD3 | the Task 14 forms equal the thesis forms (unconditionally) | T (U-G2) |
| KF-CS1 | `dVdq n x = 0 ↔ n * x ^ 2 + 4 * x - 4 = 0` | T |
| KF-CS2 | `n * x ^ 2 + 4 * x - 4 = 0 ↔ x = qStar n` (one nonnegative root, which is positive) | T |
| KF-CS3 | `dVdq n x = 0 ↔ x = qStar n` | T |
| KF-CS4 | `qStar n = 2 * (√(1 + n) − 1) / n` | T (S-3.5-PF, U-G4) |
| KF-CS5 | `n * qStar n ^ 2 / 4 = 1 - qStar n` | T (S-3.4-ENV) |
| KF-CS6 | `dVdq n x < 0 ↔ x < qStar n`, `0 < dVdq n x ↔ qStar n < x` | D |
| KF-CS7 | `dVdnu n x = 0 ↔ x = 0 ∨ x = 2`; `0 < dVdnu n x ↔ 2 < x`; `dVdnu n x < 0 ↔ 0 < x ∧ x < 2` | D (sign reading of S-3.4-NU) |
| KF-CS8 | for ν > 0, q > 0 the two partials never vanish together | D |
| KF-CE1 | `V n (qStar n) = qStar n` | T |
| KF-CE2 | `V n (qStar n) = (2 - qStar n) / (1 + n * qStar n / 2)` | T (S-3.4-ENV step) |
| KF-CE3 | `∀ x ≥ 0, V n (qStar n) ≤ V n x`, strict for `x ≠ qStar n` (`IsMinOn` and uniqueness) | T |
| KF-CM1 | `StrictAntiOn (V n) (Icc 0 (qStar n))` | T (thesis: below q⋆) |
| KF-CM2 | `StrictMonoOn (V n) (Ici (qStar n))` | T |
| KF-CM3 | at fixed x > 2, `V · x` strictly increasing on ν > 0; at 0 < x < 2 strictly decreasing; at x ∈ {0, 2} constant | T (S-3.4-NU) |
| KF-CB1 | `0 < qStar n ∧ qStar n < 1`; hence `2 * qStar n < 2` | T |
| KF-CB2 | `V n (qStar n) < 1` (the optimum is strictly below the floor) | D |
| KF-CB3 | `qStar 0 = 1`; `StrictAntiOn qStar (Ici 0)`; `qStar → 1` as ν → 0⁺; `qStar → 0` as ν → ∞ | T |
| KF-CB4 | `dVdq n 0 = -n / 2`; `V n · → ∞` as q → ∞ | T (S-4.1-SECTION) |
| KF-CK1 | `sigStar` is a positive root of 2Σ − 2λp − Πp² and the only nonnegative one | T (root) / D (uniqueness) |
| KF-CK2 | `gStar = sigStar * Pi` | T |
| KF-CK3 | `q lam Sig Pi (gStar …) = qStar (nu lam Sig Pi)`; `sigStar / floorVar = qStar (nu …)` | T |
| KF-CK4 | `variance lam Sig Pi (gStar …) = sigStar …` | T |
| KF-CK5 | `HasDerivAt (variance lam Sig Pi ·) (dVardG lam Sig Pi G) G` for G ≥ 0 | T |
| KF-CK6 | for G ≥ 0: `dVardG … G = 0 ↔ G = gStar …` | T |
| KF-CK7 | `∀ G ≥ 0, sigStar ≤ variance G`, equality iff G = gStar | T (over constant gains only) |
| KF-CK8 | Lemma 3.6: strictly decreasing on [0, G⋆], strictly increasing on [G⋆, ∞) | T (closed intervals: stronger) |
| KF-CK9 | `sigStar < floorVar`, `gStar < floorVar * Pi`, `StrictAntiOn (sigStar lam Sig ·) (Ioi 0)`, `sigStar → floorVar` as Π → 0⁺ | T |

## 5. Negative controls (registered before the proofs)

First kind, **false statements**, each refuted in Lean by an explicit point. Convention-dependent ones (Lean's a/0 = 0) are marked †.

| ID | Alteration | Witness |
|---|---|---|
| NC-C01 | ∂𝒱/∂q without the 2 in the denominator | ν = q = 1: 1/9 against 1/18 |
| NC-C02 | ∂𝒱/∂q with +4 for −4 | ν = q = 1: 1/2 against 1/18 |
| NC-C03 | ∂𝒱/∂q with its sign flipped | ν = q = 1 |
| NC-C04 | ∂𝒱/∂ν as q(2 − q)/(νq + 2)² | ν = q = 1: 1/9 against −1/9 |
| NC-C05 | ∂𝒱/∂ν as q(q − 2)/(1 + νq/2)² (Task 14 form without its 4) | ν = q = 1: −4/9 against −1/9 |
| NC-C06 | stationary point 2/(1 + √ν) | ν = 9/16: 8/7 is no zero of ∂𝒱/∂q |
| NC-C07 | stationary point (√(1 + ν) − 1)/ν | ν = 3: 1/3 is no zero |
| NC-C08 | envelope 𝒱(ν, q⋆) = 1 − q⋆ | ν = 3: 2/3 against 1/3 |
| NC-C09 | envelope 𝒱(ν, q⋆) = q⋆² | ν = 3: 2/3 against 4/9 |
| NC-C10 | bound q⋆ < 1/2 | ν = 3 |
| NC-C11 | direction swapped: 𝒱 increasing on [0, q⋆] | any ν > 0 |
| NC-C12 | no turning point: 𝒱 increasing on [0, ∞) | any ν > 0 |
| NC-C13 | ν-rule with threshold 1 | q = 3/2 |
| NC-C14 | q ≥ 0 removed: q⋆ the only zero of ∂𝒱/∂q | ν = 3, q = −2 (νq + 2 = −4 ≠ 0) |
| NC-C15 | q ≥ 0 removed: q⋆ minimises 𝒱 | ν = 1, q = −4: 𝒱 = −5 |
| NC-C16 | ν > 0 weakened to ν ≥ 0: unique stationary point | ν = 0, q = 5 |
| NC-C17 † | envelope identity at ν = −1 | 𝒱(−1, 2) = 0/0 |
| NC-C18 † | Σ = 0 in q(G⋆) = q⋆(ν) | λ = Π = 1 |
| NC-C19 | λ < 0 in q(G⋆) = q⋆(ν) | λ = −1, Σ = 4, Π = 1: −1 against 1/2 |
| NC-C20 | Riccati root with √(λ² + ΣΠ) | λ = 1, Σ = 24, Π = 1 |
| NC-C21 | q = 0 a stationary point | ∂𝒱/∂q(ν, 0) = −ν/2 |
| NC-C22 | strict minimality at every gain | G = G⋆ |

Second and third kinds, **scripts that must fail** (`controls/`): FS-C01 a true statement (KF-CE1) with a failing script; FS-C02 a false statement (NC-C08) rejected; FS-C03 KF-CS3 without q ≥ 0, rejected; AX-C01 `sorry`; AX-C02 a new axiom. A rejected script says nothing about truth; the column "statement" records it.

## 6. Out of scope

Proposition 3.1 (premise); the stochastic derivation; that the steady-state error covariance satisfies the Riccati equation, and Kalman–Bucy optimality over all estimators (premises: KF-CK7 compares constant gains in the printed formula only); physical correspondence; the τ relation (§3.8, Corollary 6.5); Lemma 7.6a; SpecCheck interoperability; the classification theorem. Upstream files and the 001A/B evidence are not modified.

## 7. Verification plan

Lean kernel and axiom audit; `leanchecker`; independent exact arithmetic (standard library); upstream Part G rerun; lean4export exports replayed by OxiLean and Nanoda; RLT SDK workspace with claim and control obligations; RLT-RV reconciliation; statement correspondence by challenge files and statement digests. SDK configuration: the accepted 0.1.0.dev3 at rlt-rv `e3d413b8`, kernel `06763c72`.

## Changes after registration

1. **KF-CK7x added (derived).** `sigStar_le_variance_of_den_pos`: σ⋆² ≤ σ²(G) for every gain with λ + G > 0, negative gains included. Reason: S-3.5 says "for every gain", and the 001A/B author reading left open whether that means G ≥ 0 or every stationary gain; the extension follows from 001B's `floor_lt_variance_iff_of_den_pos` and settles both readings. No registered target or control was changed or removed.

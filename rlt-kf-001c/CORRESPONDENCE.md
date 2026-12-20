# RLT-KF-001C correspondence register: derivatives and optimal envelope

Source: Holder, J. (2026), [10.5281/zenodo.23755886](https://doi.org/10.5281/zenodo.23755886), CC BY 4.0. Registered text: `thesis/Thesis_Draft_full.md` at `99ff3d16c88d8a65b24cc32129a87c2230d97be3`. Passages, line ranges and digests: [`sources/sources.json`](sources/sources.json). The 001A/B register ([`../rlt-kf-001/CORRESPONDENCE.md`](../rlt-kf-001/CORRESPONDENCE.md)) is inherited and unchanged. Registration made before the proofs: [`REGISTRATION.md`](REGISTRATION.md).

Layers, as in 001A/B: written expression, convention, checked mathematical relationship, physical correspondence.

## 1. Written statements

| ID | Passage | As printed |
|---|---|---|
| S-3.2-DERIV | 338–344 | ∂𝒱/∂q = ν(νq² + 4q − 4) / (2(νq + 2)²), ∂𝒱/∂ν = q(q − 2) / (νq + 2)² |
| S-3.4-ROOT | 372–378 | ∂𝒱/∂q vanishes where νq² + 4q − 4 = 0, "which has one positive root": q⋆ = 2/(1 + √(1 + ν)); 𝒱⋆ = 𝒱(ν, q⋆) = q⋆ |
| S-3.4-ENV | 380 | νq⋆²/4 = 1 − q⋆ at the root, so 𝒱⋆ = (2 − q⋆)/(1 + νq⋆/2) = q⋆; dimensionally G⋆ = σ⋆²Π |
| S-3.5 | 382–390 | Proposition 3.5: Riccati 0 = 2Σ − 2λp − Πp²; G⋆ = pΠ = −λ + √(λ² + 2ΣΠ); σ⋆² = 2Σ/(λ + √(λ² + 2ΣΠ)); minimal over constant gains; σ⋆² decreases strictly from F; G⋆ < FΠ; q⋆ = G⋆/(FΠ), σ⋆²/F = q⋆ |
| S-3.6 | 392 | Lemma 3.6: σ² strictly decreasing in G on (0, G⋆), strictly increasing on (G⋆, ∞) |
| S-3.5-PF | 394 | ∂σ²/∂G = (G² + 2λG − 2ΣΠ)/(2Π(λ + G)²), only positive zero G⋆; σ⋆² → F as Π → 0; q⋆ = 2(√(1 + ν) − 1)/ν |
| S-3.4-CONS | 398–402 | unimodal section; q⋆ < 1; 𝒱⋆ decreases strictly from 1 (ν → 0) to 0 (ν → ∞) |
| S-3.4-NU | 404 | at constant q, 𝒱 rises with ν when q > 2, falls when q < 2 |
| S-4.1-SECTION | 511–515 | section: 1 at q = 0, down to q⋆ at q⋆, up after, 1 again at q = 2, unbounded |
| S-1.2-OPT | 27 | the optimal gain never exceeds FΠ |

## 2. Definitions and conventions

Reused from 001B by import, not copied: `floorVar`, `variance`, `nu`, `q`, `V`. Both `Envelope.lean` and `ChallengeC.lean` import the accepted module `RltKf001.NormalForm`, which Lake builds from the 001A/B package by path. `scripts/check_reuse.py` finds the same closure digests for the five definitions in the accepted, independently written `rlt-kf-001/lean/Challenge.lean`, in `ChallengeC.lean` and in the 001C proof export; the SDK obligation ENV-DEFINITIONS compares all eleven definitions record by record.

| ID | Symbol | Lean (`RLT.KF001C`) |
|---|---|---|
| KF-CD-dq | ∂𝒱/∂q | `dVdq n x := n * (n * x ^ 2 + 4 * x - 4) / (2 * (n * x + 2) ^ 2)` |
| KF-CD-dn | ∂𝒱/∂ν | `dVdnu n x := x * (x - 2) / (n * x + 2) ^ 2` |
| KF-CD-q⋆ | q⋆(ν) | `qStar n := 2 / (1 + Real.sqrt (1 + n))` |
| KF-CD-p | σ⋆² = p | `sigStar lam Sig Pi := 2 * Sig / (lam + Real.sqrt (lam ^ 2 + 2 * Sig * Pi))` |
| KF-CD-G⋆ | G⋆ | `gStar lam Sig Pi := -lam + Real.sqrt (lam ^ 2 + 2 * Sig * Pi)` |
| KF-CD-dG | ∂σ²/∂G | `dVardG lam Sig Pi G := (G ^ 2 + 2 * lam * G - 2 * Sig * Pi) / (2 * Pi * (lam + G) ^ 2)` |

A partial derivative is read as `HasDerivAt` of the section, the other coordinate fixed. `HasDerivAt` is a statement about the function, not about a formula: an altered formula cannot also be its derivative, which NC-C01 to NC-C05 use. Lean reads a/0 as 0; on the registered domains no divisor vanishes.

Worked example (ν = 3): q⋆ = 2/(1 + 2) = 2/3; 𝒱(3, 2/3) = (1 + 1/3)/(1 + 1) = 2/3 = q⋆; ∂𝒱/∂q(3, 2/3) = 3(4/3 + 8/3 − 4)/(2·16) = 0. Dimensional (λ = 1, Σ = 24, Π = 1): √49 = 7, G⋆ = 6, σ⋆² = 48/8 = 6 = G⋆/Π, F = 24, ν = 48, q⋆ = 2/(1 + 7) = 1/4 = σ⋆²/F.

## 3. Assumptions

| ID | Assumption | Where used | If removed |
|---|---|---|---|
| A1–A4 | λ, Σ, Π > 0; G ≥ 0 (001A/B; A4 confirmed by the author reading) | dimensional rows KF-CK | NC-C18 (Σ = 0 †), NC-C19 (λ < 0) |
| D-S | ν > 0, q ≥ 0, the image of A1–A4 | surface rows | NC-C14, NC-C15 (q < 0), NC-C16 (ν = 0), NC-C17 (ν = −1 †) |
| D-DER | νq + 2 ≠ 0 | KF-CD1g, KF-CD2g | the derivative formulas are exactly the domain where 𝒱 is a quotient with nonzero denominator |
| E-ORTH | ξ_s and ξ_sim orthogonal | **reported, not reviewed**: Proposition 3.1's derivation | no 001C statement mentions noise; the range of application of every row depends on it |
| E-POS | Σ, λ > 0 strictly | **reported, not reviewed**; coincides with A1, A2, stated in every dimensional theorem | NC-C18, NC-C19 |

† depends on Lean's a/0 = 0.

The external audit was not available. E-ORTH and E-POS are registered as the author reported them; nothing here claims that the audit was read, or that its other findings, if any, were checked.

## 4. Checked relationships

**T** printed in the thesis, **D** newly derived (a domain extension, a sign lemma, or an implied statement). PROVED: accepted by Lean's kernel from `propext`, `Classical.choice`, `Quot.sound`, under the hypotheses the theorem states.

| Row | Statement | Lean | Src | Status |
|---|---|---|---|---|
| KF-CD1 | ∂𝒱/∂q on D-S | `hasDerivAt_V_q` | T | PROVED |
| KF-CD1g | ∂𝒱/∂q wherever νq + 2 ≠ 0 | `hasDerivAt_V_q_of_ne` | D | PROVED |
| KF-CD2 | ∂𝒱/∂ν on D-S | `hasDerivAt_V_nu` | T | PROVED |
| KF-CD2g | ∂𝒱/∂ν wherever νq + 2 ≠ 0 | `hasDerivAt_V_nu_of_ne` | D | PROVED |
| KF-CD3 | Task 14 forms = thesis forms, all real ν, q | `dVdq_task14`, `dVdnu_task14` | T | PROVED |
| KF-CS1 | ∂𝒱/∂q = 0 ⇔ νq² + 4q − 4 = 0 | `dVdq_eq_zero_iff_quadratic` | T | PROVED |
| KF-CS2 | νq² + 4q − 4 = 0 ⇔ q = q⋆, for q ≥ 0 | `quadratic_eq_zero_iff` | T | PROVED |
| KF-CS3 | ∂𝒱/∂q = 0 ⇔ q = q⋆ | `dVdq_eq_zero_iff` | T | PROVED |
| KF-CS4 | q⋆ = 2(√(1 + ν) − 1)/ν | `qStar_eq_proof_form` | T | PROVED |
| KF-CS5 | νq⋆²/4 = 1 − q⋆ | `qStar_relation` | T | PROVED |
| KF-CS6 | ∂𝒱/∂q < 0 ⇔ q < q⋆; > 0 ⇔ q > q⋆ | `dVdq_neg_iff`, `dVdq_pos_iff` | D | PROVED |
| KF-CS7 | ∂𝒱/∂ν: zero ⇔ q ∈ {0, 2}; > 0 ⇔ q > 2; < 0 ⇔ 0 < q < 2 | `dVdnu_eq_zero_iff`, `dVdnu_pos_iff`, `dVdnu_neg_iff` | D | PROVED |
| KF-CS8 | no joint stationary point for ν, q > 0 | `no_joint_stationary` | D | PROVED |
| **KF-CE1** | **𝒱(ν, q⋆) = q⋆** | `V_qStar` | T | PROVED |
| KF-CE2 | 𝒱⋆ = (2 − q⋆)/(1 + νq⋆/2) | `V_qStar_step` | T | PROVED |
| **KF-CE3** | **q⋆ the unique minimiser over q ≥ 0** | `V_qStar_le`, `V_qStar_lt`, `V_isMinOn`, `V_eq_min_iff` | T | PROVED |
| KF-CM1 | strictly decreasing on [0, q⋆] | `V_strictAntiOn` | T | PROVED |
| KF-CM2 | strictly increasing on [q⋆, ∞) | `V_strictMonoOn` | T | PROVED |
| KF-CM3 | in ν: rising for q > 2, falling for 0 < q < 2, constant 1 at q ∈ {0, 2} | `V_nu_strictMonoOn`, `V_nu_strictAntiOn`, `V_nu_const` | T | PROVED |
| KF-CB1 | 0 < q⋆ < 1; 2q⋆ < 2 | `qStar_pos`, `qStar_lt_one`, `two_mul_qStar_lt_two` | T | PROVED |
| KF-CB2 | 𝒱⋆ < 1 | `V_qStar_lt_one` | D | PROVED |
| KF-CB3 | q⋆(0) = 1; strictly decreasing on ν ≥ 0; → 1 at 0⁺; → 0 at ∞ | `qStar_zero`, `qStar_strictAntiOn`, `tendsto_qStar_zero`, `tendsto_qStar_atTop` | T | PROVED |
| KF-CB4 | ∂𝒱/∂q(ν, 0) = −ν/2; 𝒱 → ∞ as q → ∞ | `dVdq_zero`, `tendsto_V_atTop` | T | PROVED |
| KF-CK1 | σ⋆² > 0 solves the Riccati equation; the only nonnegative root | `sigStar_pos`, `sigStar_riccati`, `riccati_root_unique` | T / D | PROVED |
| KF-CK2 | G⋆ = σ⋆²Π | `gStar_eq` | T | PROVED |
| KF-CK3 | σ⋆²/F = q⋆(ν); q(G⋆) = q⋆(ν) | `sigStar_div_floor`, `q_gStar` | T | PROVED |
| KF-CK4 | σ²(G⋆) = σ⋆² | `variance_gStar` | T | PROVED |
| KF-CK5 | ∂σ²/∂G | `hasDerivAt_variance`, `hasDerivAt_variance_of_ne` | T | PROVED |
| KF-CK6 | only nonnegative zero of ∂σ²/∂G is G⋆ | `dVardG_eq_zero_iff` | T | PROVED |
| KF-CK7 | σ⋆² ≤ σ²(G) for G ≥ 0, equality iff G = G⋆ | `sigStar_le_variance`, `variance_eq_sigStar_iff` | T | PROVED |
| KF-CK7x | σ⋆² ≤ σ²(G) for every G with λ + G > 0 (added after registration) | `sigStar_le_variance_of_den_pos` | D | PROVED |
| KF-CK8 | Lemma 3.6 on [0, G⋆] and [G⋆, ∞) | `variance_strictAntiOn`, `variance_strictMonoOn` | T (stronger) | PROVED |
| KF-CK9 | σ⋆² < F; G⋆ < FΠ; σ⋆² strictly decreasing in Π; → F at Π → 0⁺ | `sigStar_lt_floor`, `gStar_lt`, `sigStar_strictAntiOn`, `tendsto_sigStar_zero` | T | PROVED |

57 registered statements; `lean/ChallengeC.lean` states them admitted. ChallengeC is extracted mechanically from the statement lines of `Envelope.lean` (`scripts/make_challenge.py`), so the statement check proves that the kernel accepted exactly those statements on exactly those definitions. **That those statements are what the thesis says is the reading in this table**, written by the party that wrote the proofs.

### Proposition 3.5, part by part

| Part | Status |
|---|---|
| p = 2Σ/(λ + √(λ² + 2ΣΠ)) is a positive root of 0 = 2Σ − 2λp − Πp², and the only nonnegative one | PROVED (KF-CK1) |
| G⋆ = pΠ = −λ + √(λ² + 2ΣΠ); q⋆ = G⋆/(FΠ); σ⋆²/F = q⋆ | PROVED (KF-CK2, KF-CK3) |
| G⋆ minimises the printed σ² over constant gains | PROVED for G ≥ 0 (KF-CK7) and for λ + G > 0 (KF-CK7x) |
| σ⋆² decreases strictly from F; G⋆ < FΠ | PROVED (KF-CK9) |
| The steady-state error covariance satisfies this Riccati equation; the constant-gain filter at G⋆ is the steady-state Kalman–Bucy filter, optimal among all estimators | **PREMISE**, unverified here |
| The printed σ² is the relay's stationary variance (Proposition 3.1) | **PREMISE** (001A/B), unverified here |

### Upstream verification, for comparison

Task 14 Part G (G2, G4) checks the derivative and q⋆ identities with SymPy on positive symbols, in the proof form of q⋆; 001A/B reproduced it. It does not check the domain of the root, uniqueness, minimality, monotonicity or limits. The thesis cites Task 8 (T8.1) for Lemma 3.6 symbolically and Tasks 1 and 7 for Proposition 3.5. 001C neither depends on nor reruns T8.1.

## 5. Physical correspondence

NOT ESTABLISHED, and no evidence for it is offered.

## 6. Points for the author

1. **"One positive root" needs q ≥ 0 to mean "one stationary point".** For ν > 0 the quadratic also has the negative root −2/(√(1 + ν) − 1), where νq + 2 = −2√(1 + ν) ≠ 0, so 𝒱 is defined and ∂𝒱/∂q vanishes there too (NC-C14: ν = 3, q = −2). The sentence is exact as printed; the uniqueness of the stationary point rests on A4, which the author confirmed for 001A/B.
2. **Lemma 3.6 holds on closed intervals.** σ² is strictly decreasing on [0, G⋆] and strictly increasing on [G⋆, ∞), G = 0 included (∂σ²/∂G(0) = −Σ/λ²).
3. **"For every gain".** Proved for G ≥ 0 and for every stationary gain λ + G > 0 (KF-CK7x), so both readings hold.
4. **"From 1 (ν → 0)".** Read as the limit at 0⁺; the formula also gives q⋆(0) = 1 at the excluded boundary.
5. **The ν-rule at q = 0.** 𝒱 is constant in ν at q = 0 and q = 2; "falls when q < 2" holds for 0 < q < 2.

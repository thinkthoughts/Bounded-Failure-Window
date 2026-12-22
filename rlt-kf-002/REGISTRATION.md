# RLT-KF-002 registration: correlation time at matched variance

Registered **before** any RLT-KF-002 proof or check was written. Later changes are listed at the end with their reason; nothing above that list is edited after the first commit of this file.

- Mathematical source: `99ff3d16c88d8a65b24cc32129a87c2230d97be3`, `thesis/Thesis_Draft_full.md` (SHA-256 `f8d0b94a632b3b91ac04579d925b1409abcb694772fdf63b95ce0cabc52111d1`), section 6.2: Proposition 6.10 and Counterexample 6.11.
- Documentation baseline: `4fb4059d841d407cb30bd7236c014f88cf1580a2` (accepted 001C). Nothing at that commit is modified.
- Passages, line ranges and digests: [`sources/sources.json`](sources/sources.json), checked by `sources/check_sources.py`.
- Context: John Holder confirmed all eight 001C readings; the matched-variance τ relation is the next agreed item. The independent VPS reconciliation of that reading is reported by Dan Hawkley as passed and is published separately; it is not evidence here.

## 1. Source statements

| ID | Lines | As printed |
|---|---|---|
| S-2.1-CONV | 122–130 | sweep domain open, endpoints never belong to it; failure set {θ : σ²(θ) > R²} for R² > 0 (strict); class by components, a window component is bounded away from both ends |
| S-1.5-ROW | 71 | matched-variance τ, optimal filter: window, Empty |
| S-6.4-RIC | 855–870 | measurement differencing; R_v, cross-intensity 2Σ; 0 = −2λP + 2Σ − (hP + 2Σ)²/R_v, h = 1/τ − λ |
| S-6.2-NOISE | 919–925 | C_η(u) = v e^(−\|u\|/τ), S_η(ω) = 2vτ/(1 + τ²ω²) |
| S-6.10-ROOT | 927–935 | "The optimal stationary error is the positive root of" A(τ)P² + BP − C = 0, A = (1 − λτ)²/τ, B = 4(Σ + λv), C = 4Σv; "that is P = 2C/(B + √(B² + 4AC))" |
| S-6.10-1 | 937 | P strictly decreasing in A, "so it is unimodal in τ, with its maximum at τ = 1/λ and P_max = Σv/(Σ + λv)" |
| S-6.10-2 | 938 | A(τ) = A(1/(λ²τ)), "so P is symmetric in log τ about τ = 1/λ" |
| S-6.10-3 | 939 | P ~ 2√(Σvτ) as τ → 0; P ~ (2/λ)√(Σv/τ) as τ → ∞ |
| S-6.10-4 | 940–948 | 0 < R² < P_max: failure set is the window (τ₋, τ₊); R² ≥ P_max: Empty; τ± = ((2λ + A_R) ± √(A_R(4λ + A_R)))/(2λ²), A_R = (C − BR²)/R⁴, τ₋τ₊ = 1/λ² |
| S-6.10-PF | 950 | R_v = 2Σ + 2v/τ; multiplying by −τR_v gives the quadratic; one positive root, decreasing in A ≥ 0; set P = R², solve for A, then λ²τ² − (2λ + A_R)τ + 1 = 0 |
| S-6.11 | 954 | "the optimal filter never produces a window" fails along matched-variance τ: the optimal failure set is a window for every 0 < R² < P_max |
| S-6.10-VER, S-A-REG | 976–977, 1561–1562 | printed verification status |
| U-T10.1h, U-T10.6-P, U-T10.6-DIAG, U-P10-T10.6, U-T13-ROW16 | see sources.json | upstream checks to be reproduced |

## 2. Definitions (Lean namespace `RLT.KF002`, all over ℝ)

| ID | Symbol | Lean |
|---|---|---|
| KT-D-A | A(τ) | `coefA lam tau := (1 - lam * tau) ^ 2 / tau` |
| KT-D-B | B | `coefB lam Sig v := 4 * (Sig + lam * v)` |
| KT-D-C | C | `coefC Sig v := 4 * Sig * v` |
| KT-D-root | 2C/(B + √(B² + 4AC)) | `rootP A B C := 2 * C / (B + Real.sqrt (B ^ 2 + 4 * A * C))` |
| KT-D-P | P(τ) | `errP lam Sig v tau := rootP (coefA lam tau) (coefB lam Sig v) (coefC Sig v)` |
| KT-D-max | P_max | `peakP lam Sig v := Sig * v / (Sig + lam * v)` |
| KT-D-AR | A_R, with r = R² | `thrA lam Sig v r := (coefC Sig v - coefB lam Sig v * r) / r ^ 2` |
| KT-D-τ∓ | τ₋, τ₊ | `tauMinus`, `tauPlus lam Sig v r := ((2 * lam + thrA ..) ∓ Real.sqrt (thrA .. * (4 * lam + thrA ..))) / (2 * lam ^ 2)` |
| KT-D-F | 𝓕(R²) | `failureSet lam Sig v r := {tau | 0 < tau ∧ r < errP lam Sig v tau}` |
| KT-D-W | "a window" | `IsWindow S := ∃ a b, 0 < a ∧ a < b ∧ S = Set.Ioo a b` |

The tolerance R² is one real variable `r`; R⁴ is `r ^ 2`. No definition of 001A/B or 001C is used, so none is imported or restated.

## 3. Hypotheses

| ID | Item |
|---|---|
| H-λ, H-Σ, H-v | λ > 0, Σ > 0, v > 0. λ, Σ > 0 are the confirmed standing assumptions; v > 0 is a noise variance, **not printed as a hypothesis**, and is put to the author |
| H-τ | τ > 0 (S-2.1: endpoints excluded; an Ornstein–Uhlenbeck correlation time) |
| H-r | R² > 0 (S-2.1 C3) |
| H-abc | general root statements: A ≥ 0, B > 0, C > 0, the image of the above |
| B-deg | A = 0 exactly at τ = 1/λ: the equation is linear there, BP = C. The printed closed form covers it; the textbook form (−B + √(B² + 4AC))/(2A) does not |
| B-0, B-∞ | τ → 0⁺ and τ → ∞ are limits only |

Premises, unverified here: that the differenced observation has intensities R_v and 2Σ; that the steady-state error covariance satisfies the printed Riccati equation and is its positive root; optimality over all estimators; existence and uniqueness of the stationary regime. Physical validity is not addressed.

## 4. Targets

**T** printed in the thesis (or in its proof); **D** derived here.

| ID | Request item | Statement | Src |
|---|---|---|---|
| KT-Q1 | 1 | for Σ, v, τ > 0: the printed Riccati equation holds for P iff A P² + B P − C = 0 (algebra of the proof step only) | T |
| KT-R1 | 1 | for A ≥ 0, B > 0, C > 0: `rootP` is positive, solves the equation, and p > 0 solves it iff p = `rootP`; hence ∃! | T |
| KT-R2 | 1 | the same for the registered coefficients at λ, Σ, v, τ > 0 | T |
| KT-R3 | 2 | `rootP 0 B C = C / B`; A(τ) = 0 iff τ = 1/λ; for A > 0, `rootP` = (−B + √(B² + 4AC))/(2A) | T / D (last) |
| KT-M1 | 3 | P strictly decreasing in A on [0, ∞) | T |
| KT-U1 | 4 | A strictly decreasing on (0, 1/λ], strictly increasing on [1/λ, ∞) | T ("the shape of A") |
| KT-U2 | 4 | P strictly increasing on (0, 1/λ], strictly decreasing on [1/λ, ∞) | T |
| KT-U3 | 4 | P(τ) ≤ P_max for τ > 0, equality iff τ = 1/λ | T |
| KT-P1 | 5 | P(1/λ) = P_max | T |
| KT-P2 | 5 | P_max = Fv/(F + v) with F = Σ/λ; P_max < F and P_max < v | D |
| KT-S1 | 6 | A(1/(λ²τ)) = A(τ), P(1/(λ²τ)) = P(τ) | T |
| KT-S2 | 6 | P(e^(−log λ + s)) = P(e^(−log λ − s)) for every real s | T |
| KT-S3 | 6 | for τ₁, τ₂ > 0: P(τ₁) = P(τ₂) iff τ₁ = τ₂ or τ₁τ₂ = 1/λ² | D |
| KT-A1 | 7 | ratio asymptotics: P/(2√(Σvτ)) → 1 as τ → 0⁺; P/((2/λ)√(Σv/τ)) → 1 as τ → ∞ | T |
| KT-A2 | 7 | the same as `Asymptotics.IsEquivalent` | T (second reading of ~) |
| KT-A3 | 7 | ordinary limits: P → 0 as τ → 0⁺ and as τ → ∞ | D (implied by KT-A1, weaker) |
| KT-W1 | 8 | for r > 0: A_R > 0 iff r < P_max | D |
| KT-W2 | 8 | for 0 < r < P_max: 0 < τ₋ < 1/λ < τ₊ | T / D (position of 1/λ) |
| KT-W3 | 8 | τ₋τ₊ = 1/λ² | T |
| KT-W4 | 8 | λ²τ² − (2λ + A_R)τ + 1 = 0 iff τ ∈ {τ₋, τ₊}; P(τ₋) = P(τ₊) = r | T |
| KT-W5 | 8 | failure set = (τ₋, τ₊) | T |
| KT-E1 | 9 | r ≥ P_max: failure set = ∅; for r > 0, failure set = ∅ iff P_max ≤ r | T / D (converse) |
| KT-X1 | 10 | for every 0 < r < P_max the failure set is a window; "for all positive λ, Σ, v, R² the failure set is not a window" is false | T |
| KT-X2 | 10 | λ = Σ = v = 1, R² = 4/9: the failure set is (1/4, 4) | D (instance) |
| KT-X3 | 10 | for r > 0: the failure set is a window iff r < P_max | D |
| KT-X4 | 10 | at R² = F, and at every R² ≥ F, the failure set is empty: this window never reaches the floor | D |

"~" is registered as a **ratio limit**. A ratio limit implies the ordinary limit and is not implied by it; control NC-T19 proves the second half.

Counterexample 6.11 also says that the refuted sentence holds along precision (Theorem 3.4) and along matched-zero-frequency τ (Theorem 6.6). Those two comparisons are cited statements, outside this registration (the strict decrease of σ⋆² in Π is 001C row KF-CK9; Theorem 6.6 is unverified by RLT).

## 5. Negative controls (registered before the proofs)

False statements, each to be refuted in Lean. † marks dependence on Lean's a/0 = 0. Unless stated, λ = Σ = v = 1, where τ = 4 gives A = 9/4, B = 8, C = 4, P = 4/9.

| ID | Kind | Alteration | Witness |
|---|---|---|---|
| NC-T01 | coefficient | B = 2(Σ + λv): its root solves the registered equation | τ = 1 |
| NC-T02 | coefficient | C = 2Σv | τ = 1 |
| NC-T03 | coefficient | discriminant B² + AC | τ = 4 |
| NC-T04 | root selection | 2C/(B − √(B² + 4AC)), which does solve the equation, is positive | τ = 4: −4 |
| NC-T05 † | root selection | (−B + √(B² + 4AC))/(2A) solves the equation for every A ≥ 0 | A = 0 |
| NC-T06 | root selection | uniqueness without positivity: every real root equals P | τ = 4: −4 |
| NC-T07 | hypothesis | A ≥ 0 dropped: ∃! positive root | A = −1, B = 3, C = 2: roots 1 and 2 |
| NC-T08 | hypothesis | C > 0 weakened to C ≥ 0: a positive root exists | C = 0 |
| NC-T09 | hypothesis | λ > 0 dropped: P_max is attained at some τ > 0 | λ = −1, Σ = 2, v = 1 |
| NC-T10 † | hypothesis | τ = 0 admitted: P strictly increasing on [0, 1/λ] | A(0) = 1/0 |
| NC-T11 | coefficient | A = (1 − λτ)/τ keeps the reciprocal symmetry | τ = 4 |
| NC-T12 | coefficient | A = (1 − λτ)² keeps the reciprocal symmetry | τ = 4 |
| NC-T13 | symmetry | partner 1/(λτ) | λ = 2, τ = 1 |
| NC-T14 | symmetry | linear symmetry P(1/λ + d) = P(1/λ − d) | d = 1/2 |
| NC-T15 | direction | P increasing in A | A = 0, 9/4 |
| NC-T16 | maximum | maximum at τ = 1/λ² | λ = 2 |
| NC-T17 | maximum | P_max = Σv/(Σ + v) | λ = 2 |
| NC-T18 | asymptotics | P ~ √(Σvτ) at 0⁺ | ratio limit 2 |
| NC-T19 | asymptotics | f → 0 at 0⁺ implies f/(2√(Σvτ)) → 1 | f = 0 |
| NC-T20 | asymptotics | P ~ 2√(Σv/τ) at ∞ (factor 1/λ dropped) | λ = 2 |
| NC-T21 | window | A_R = (C − BR²)/R² | r = 4/9 |
| NC-T22 | window | radicand A_R(2λ + A_R) | r = 4/9 |
| NC-T23 | window | τ₋τ₊ = 1/λ | λ = 2 |
| NC-T24 | window | closed window [τ₋, τ₊] | r = 4/9 |
| NC-T25 | threshold | weak failure convention P ≥ R²: empty at R² = P_max | τ = 1/λ |
| NC-T26 | threshold | a window for every 0 < R² < F | r = 3/4 |
| NC-T27 | hypothesis | R² = 0 admitted: the failure set is a window | r = 0 |

Scripts that must fail (`controls/`): FS-T01 a true statement (KT-P1) with a failing script; FS-T02 a false statement (NC-T17) rejected; FS-T03 KT-R1 uniqueness without positivity, rejected; AX-T01 `sorry`; AX-T02 a new axiom. A rejected script says nothing about truth.

## 6. Out of scope

The stochastic Riccati derivation and optimality (premises, section 3); Propositions 6.4 to 6.9 and 6.12; Theorem 6.6; the causal-garbling explanation (chapter 7); Lemma 7.6a; the v1.2 revisions; every finding of the external audit. Noah Cohen's audit (`rlt-kf-001c/EXTERNAL_AUDIT_ROUND_2.md`) was read as context: it is supplementary research evidence, not an RLT result, and lists no finding against Proposition 6.10 or Counterexample 6.11 in that register.

## 7. Verification plan

1. Lean 4.37.0 kernel at the pinned Mathlib, axiom audit, `leanchecker`.
2. Independent computation, standard library only, no upstream code: exact rational decisions of every inequality from the printed closed forms, high-precision ratio asymptotics, and a separately derived Wiener-filter value of P. Agreement with the Wiener value is supporting evidence for the premise, not a proof of it.
3. Upstream: T10.1 block (h), T10.6 and its diagnosis; T13 C2 rows 15 and 16, with cached row files removed first so that they are recomputed. T10.6 is expected to print its recorded **FAIL** (zero-limit criterion); reproduction means the same verdict, part by part.
4. Exports replayed by OxiLean and Nanoda; RLT SDK workspace; RLT-RV reconciliation. SDK configuration: the accepted 001C baseline, SDK 0.1.0.dev3 at rlt-rv `e3d413b8`, kernel `06763c72`. No newer integration is compared in this stage.
5. Outcomes kept apart: PASS, FAIL, TIMEOUT, NOT_RUN, and for engines rejected against unsupported.
6. Stop at Dan Hawkley's independent VPS acceptance.

RLT-RV expectations fixed now: source, independent check and formal rows VERIFIED_PASS; source reading CLAIMED_PASS; stochastic derivation and optimality UNRESOLVED; overall therefore INCOMPLETE.

## Changes after registration

No target, hypothesis or control was added, removed or altered.

1. **Export opening (section 7, item 4).** The compared exports list the eleven definitions and the 64 library constants of the registered statements before the statements (`OPENING` in `scripts/targets.py`). Reason: with the statements alone, 36 of 46 statement digests differed between proof and challenge exports although the terms were the same up to binder names; see REPORT.md, "Found along the way". The change concerns the order of records in the files, made before any SDK workspace or RLT-RV run.
2. **Independent check, premise part (section 7, item 2).** Added to the Wiener value: the exact Gaussian conditional variance of the state given finitely many samples of the observation. Supporting evidence for the premise only.

# RLT-KF-006 correspondence register: Corollary 7.3

Source: Holder, J. (2026), [10.5281/zenodo.23755886](https://doi.org/10.5281/zenodo.23755886), version 1.1, PDF p. 55 (printed 45). Reading: [`REGISTRATION.md`](REGISTRATION.md), section 3. Statements on one page: [`lean/ChallengeJ.lean`](lean/ChallengeJ.lean). This register is the implementer's reading and is open to John Holder's.

PROVED: accepted by Lean's kernel from `propext`, `Classical.choice`, `Quot.sound`, under the hypotheses the theorem states. **T** printed, **C** corrected or completed formulation, **D** derived extension. H2′ in the PDF is C2′ in the repository draft and in the author's note.

## 1. Conventions

| Printed | Lean (`RLT.KF006`) | Remark |
|---|---|---|
| θ₁ ⪯c θ₂ | `CausalLE L₁ L₂` | Definition 7.1 for joint laws, through the accepted `KF003.CausalGarbling`: U independent of the pair, equality of joint laws, arbitrary (nonlinear) garblings |
| P(θ) | `err L A z`; `phaseErr L A t` | error of a target z(s) from the observations in A; at time t |
| 𝓕(R²) | `failureSet D P R` | {θ ∈ D : P(θ) > R} |
| domain D | any `Set ℝ` with `OrdConnected` | the printed open interval is one case |
| ℓ, h, k | `LowerRay`, `UpperRay`, `HasWindow` | for open D, `window_iff_component` gives the printed "component bounded away from both ends" |
| "Empty, All, or a lower ray", windows impossible | `LowerClass D F` | |
| initial segment | "η ≤ θ ∈ F, η ∈ D ⇒ η ∈ F" | |
| jointly stationary; cyclostationary | `Cyclostationary L A T` for all T; for one T | invariance of the joint law under the time shift |
| averaged error | `average T Q` | T⁻¹∫₀ᵀ |

## 2. The corollary, clause by clause

| Printed | Lean | Src | Status |
|---|---|---|---|
| Theorem 7.2 | `err_le_of_causalLE` (KJ-O1) | T; (< t) and other lower sets: D | PROVED |
| "P is non-increasing" | `corollary_7_3`, first clause | T | PROVED |
| "every optimal failure set is an initial segment" | second clause; `initial_segment` | T | PROVED |
| "Empty, All, or a lower ray at every R²" | third clause, **from the order alone** | T, with fewer hypotheses | PROVED |
| "Windows, two rays and mixed classes are impossible" | third clause (`LowerClass`) | T, with fewer hypotheses | PROVED |
| "for continuous P it is open, hence Empty, the whole domain, or (θ₋, x)" | fourth clause: ∅, D, or D ∩ (−∞, x) with P(x) = R² | C | PROVED |
| "(and satisfies H2′)" | absent from every hypothesis | C | redundant |
| "For the reverse ordering …" | `corollary_7_3_reverse` (KJ-O4) | T | PROVED |

## 3. Question 1: is H2′ a hypothesis?

| Statement | Lean | Src | Status |
|---|---|---|---|
| The class follows from monotonicity; continuity and H2′ are unused | `class_of_antitone`, `class_of_monotone` | D | PROVED |
| With continuity: ∅, D or D ∩ (−∞, x), P(x) = R², x the first point outside | `trichotomy_lower`, `trichotomy_upper` | C | PROVED |
| All failure sets are relatively open ⇔ P is right-continuous (P ≥ 0 non-increasing) | `open_iff_right_continuous` | D | PROVED |
| Empty ⇔ sup P ≤ R²; All ⇔ R² < inf P, or R² = inf P unattained | `thresholds` | C of Theorem 2.4's end rule | PROVED |
| The limits asked for by H2′ exist automatically | `limits_exist` | D | PROVED |
| Equality and plateaus: a plateau at height R² lies outside 𝓕; P ≥ R² closes the right end | `plateau_excluded`, `nonstrict_lower` | C | PROVED |
| H2′ does **not** follow from the other hypotheses | `ncJ01_infinitely_many_plateaus` | D | PROVED |

**Verdict: H2′ is redundant for the corollary.** It is a real restriction (NC-J01), and the corollary holds without it. Its place is Theorem 2.4, for curves that may turn.

## 4. Question 2: endpoints

For continuous P, F is ∅, D, or:

| Domain | order as printed: F | x ranges over | reverse order: F | x ranges over |
|---|---|---|---|---|
| (a, b) | (a, x) | (a, b) | (x, b) | (a, b) |
| [a, b) | **[a, x)** | (a, b) | (x, b) | [a, b) |
| (a, b] | (a, x) | (a, b] | **(x, b]** | (a, b) |
| [a, b] | **[a, x)** | (a, b] | **(x, b]** | [a, b) |
| (a, ∞) | (a, x) | (a, ∞) | (x, ∞) | (a, ∞) |
| [a, ∞) | **[a, x)** | (a, ∞) | (x, ∞) | [a, ∞) |
| (−∞, b) | (−∞, x) | (−∞, b) | (x, b) | (−∞, b) |
| (−∞, b] | (−∞, x) | (−∞, b] | **(x, b]** | (−∞, b) |
| ℝ | (−∞, x) | ℝ | (x, ∞) | ℝ |

`endpoint_forms_lower`, `endpoint_forms_upper` (C, PROVED). Every form occurs: `every_form_occurs` (D, PROVED). When D contains its right end b, x = b is possible: the domain without its last point.

## 5. Question 3: which metric?

| Metric | Conclusion | Assumptions beyond the order | Lean | Src |
|---|---|---|---|---|
| P(θ, t), t fixed on the common time axis | Corollary 7.3 | none | `corollary_7_3` with A = (≤ t) | T |
| P(θ), pair jointly stationary | Corollary 7.3; P is free of t | none | `phaseErr_const` | T |
| worst phase, sup over t | Corollary 7.3; F = ⋃ₜ Fₜ; open right end from continuity at each t | P bounded in t | `worst_phase` | D |
| best phase, inf over t | non-increasing, classes; open right end can fail (NC-J10) | none | `best_phase` | D |
| average over one fixed window | non-increasing | measurable, bounded in t | `window_average` | T (7.14) |
| average over the sweep's own period T(θ) | non-increasing, classes | cyclostationary with period T(θ); measurable, bounded in t | `own_period_average` | D |
| the same, open right end | continuity of the average | continuity at almost every fraction of the period | `average_continuous` | D |
| error at a fixed fraction of the sweep's own period | **fails** (NC-J08) | | | D |

A signal that is continuous in mean square with bounded variance supplies "measurable" and "bounded" (`phaseErr_measurable`, `err_bounds`). All together: `corollary_7_3_cyclostationary`. PROVED throughout.

## 6. How much the corollary says

`realisation` (KJ-O6, D, PROVED): for any signal and any non-increasing p with values in [0, 1] there is a causally ordered sweep with error p(θ)·Var s(t) at every t, jointly stationary with a stationary signal. Monotonicity is therefore all that the causal order imposes on P.

`precision_sweep` (KJ-O5, T, PROVED): the instance of Proposition 7.7(a), for every signal density of 004, S_s > 0 not assumed. Continuity of P in Π comes from Proposition 3.5 and is outside; the class needs only the order.

## 7. What each hypothesis does

| Altered | Control |
|---|---|
| continuity dropped, openness kept | NC-J02: F = (0, ½] |
| domain with its left end, form (θ₋, x) kept | NC-J03 |
| ≥ for > | NC-J04 |
| **causality** dropped (Counterexample 7.12) | NC-J05: whole paths ordered both ways, continuous P, a window |
| U independent of the signal alone | NC-J06: the same |
| separate laws for the joint law | NC-J07: the same |
| fixed fraction of a varying period | NC-J08 |
| averages for the causal order | NC-J09, compare Proposition 7.16 |
| best phase for worst phase | NC-J10 |
| order on part of the domain | NC-J11: the printed latency sweep, a window at θ = 1 |

PC-J is a strict instance on (0, 1). Pairwise independence and laws at single times are refuted in 003 (`ncG01`, `ncG04`, `ncG05`).

## 8. What is reused

003: `mse`, `sig`, `path`, `obsField`, `Garbling`, `CausalGarbling`, `lemma76a_core`, `mse_eq_of_law`, `mse_comp_map`, `mse_pythagoras`, `mse_le_of_measurable`, `mse_antitone`, `residual_orthogonal`. 004, for `precision_sweep` only: `Model`, `obs`, `jointLaw`, `additive_of_dominates`, `AdditiveLE.causal`, `filtering_error_le`. All imported, nothing copied. Followed through the dependencies of every registered theorem: `theorem_7_6` and `dominates_of_path` are used nowhere.

## 9. Remaining premises

That a physical sweep satisfies Definition 7.1; continuity of P along a given sweep, where an open right end is claimed; the formula of Proposition 7.11 in NC-J11.

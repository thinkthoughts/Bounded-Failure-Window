# RLT-KF-006 registration: Corollary 7.3, optimal failure sets along causal orderings

30 December 2026. Requested by Dan Hawkley. Committed before any proof.

- Branch `rlt-kf-006`, from the author-confirmed 005 baseline `c1abcf0cfab584c4824de8ab20643947c962e38e`.
- Source: Holder, J. (2026), [10.5281/zenodo.23755886](https://doi.org/10.5281/zenodo.23755886), v1.1, CC BY 4.0: `thesis/Holder_2026_Shape_Classification_of_Failure-Sets.pdf` at `99ff3d16`, SHA-256 `d5e9e884…ca45ea`. Digests and passages: [`sources/sources.json`](sources/sources.json).
- Scope: `rlt-kf-005/AUTHOR_READING.md`, answer 12 (John Holder, relayed 29 December 2026), with the readings of 001D, 003 and 004.

## 1. The printed statement (PDF p. 55, printed 45)

> **Corollary 7.3 (no optimal windows along causal orderings).** Suppose θ₁ < θ₂ implies θ₁ ⪯c θ₂ on the whole domain. Then P is non-increasing, so every optimal failure set is an initial segment of the domain. If moreover P is continuous (and satisfies H2′), the optimal failure set is Empty, All, or a lower ray at every R². For the reverse ordering it is Empty, All, or an upper ray. Windows, two rays and mixed classes are impossible.

Printed proof: a superlevel set of a non-increasing function is an initial segment; for continuous P it is open, hence Empty, the whole domain, or (θ₋, x); plateaus are allowed by Theorem 2.4.

**Name of the condition.** The PDF prints H2′ (p. 17, printed 7). The repository draft, the register and the author's note call the same condition C2′. H2′: σ² is continuous on D with finitely many pieces, each strictly monotone or constant, and has limits L± at the ends in [0, ∞].

| Printed element | Kind |
|---|---|
| Definition 7.1 for every pair θ₁ < θ₂ of the domain | hypothesis |
| P continuous | hypothesis of the second sentence |
| H2′ | hypothesis, in brackets; under investigation (question 1) |
| H1: the domain is an open interval | standing convention of Chapter 2; under investigation (question 2) |
| P(θ) free of t: (s, Y_θ) jointly stationary | standing convention of §7.1; under investigation (question 3) |
| P non-increasing | conclusion 1 |
| initial segment | conclusion 2 |
| Empty, All or lower ray; upper ray for the reverse order | conclusion 3 |
| windows, two rays, mixed classes impossible | conclusion 4 |

## 2. Dependency graph

```
Definition 7.1 ──► Theorem 7.2 (003: causal_transferred, lemma76a_transferred)
                        │  for every t, every lower set of observation times
                        ▼
                   P non-increasing ─────────► initial segment ──► classes (ℓ, h, k)
                        │                            │
     (question 3)       │        continuity of P ────┴──► open right end ──► (θ₋, x), [θ₋, x)
  P(θ, t) ──► worst phase, averages                                     (questions 1 and 2)
Counterexample 7.12 ──► control: causality
Theorem 2.4 (H2′) ──► compared with the result, used nowhere
```

| Used | From |
|---|---|
| `mse`, `sig`, `path`, `obsField`, `Garbling`, `CausalGarbling` | 003 |
| `lemma76a_transferred`, `mse_eq_of_law`, `mse_comp_map`, `mse_pythagoras`, `mse_le_of_measurable`, `mse_antitone`, `residual_orthogonal` | 003 |
| `CausalLE`, `Model`, `additive_of_dominates`, `AdditiveLE.causal` | 004, for the precision sweep only |

All are imported by path and never copied. No operator class of Proposition 7.5(2), no spectrum and no positivity of S_s enters Corollary 7.3. `KF004.theorem_7_6` is not used.

## 3. Reading, fixed in advance

- **Sweep.** For each θ a joint law of (s, Y_θ): s in any measurable space, Y_θ a process on a preordered time set, whose value space may depend on θ. No Gaussian law, linearity or stationarity is assumed.
- **θ₁ ⪯c θ₂.** Definition 7.1 as accepted in 003: some probability space carries (s, Y₂) with the law of θ₂, a U independent of the **pair** (s, Y₂), and Y′ with Y′(≤ t) measurable for σ(Y₂(≤ t)) ∨ σ(U) at every t, such that (s, Y′) has the **joint** law of θ₁. Garblings may be nonlinear.
- **P.** P(θ, t) = 𝔼[(z_t − 𝔼[z_t | Y_θ(u ≤ t)])²] for a square-integrable target z_t = f_t(s), raw σ-fields.
- **Failure set.** F = {θ ∈ D : P(θ) > R²}, strict, R² real.
- **Domain.** D is any interval (order-connected set of reals), with or without its ends, bounded or not. The printed H1 is the open case.
- **Classes on such a domain.** ℓ = 1: F contains every point of D up to some point of F. h = 1: likewise upwards. A window component is a component of F with points of D outside F on both sides. For open D these are the printed definitions; the equivalence for window components is a target (KJ-E4).
- **Phase.** (s, Y) is cyclostationary with period T when its joint law is invariant under the shift of time by T.

## 4. Targets

**T** printed, **C** corrected or completed formulation of a printed statement, **D** derived extension.

### Order

| ID | Statement | Src |
|---|---|---|
| KJ-O1 | Theorem 7.2 with any lower set A of observation times: A = (≤ t) and A = (< t) included | T for ≤ t, D |
| KJ-O2 | P(θ, t) of the law equals the error of every process with that law | D |
| **KJ-O3** | **Corollary 7.3**: P non-increasing; F an initial segment; classes; for continuous P, Empty, All or D ∩ (−∞, x) | T, **without H2′** |
| **KJ-O4** | the reverse ordering | T, without H2′ |
| KJ-O5 | instance: the precision sweep of 004 for every admissible signal density, with no positivity assumed | T (7.7(a)) |
| KJ-O6 | realisation: every non-increasing function p with values in [0, 1] is, times the variance of the target, the error P of a causally ordered sweep | D (the corollary says all there is to say) |

### Question 1: H2′, plateaus, equality

| ID | Statement | Src |
|---|---|---|
| **KJ-S1** | P non-increasing: F is an initial segment, on any ordered domain | T |
| **KJ-S2** | P non-increasing, **continuity not assumed**: F is Empty, All or has ℓ = 1, h = 0; and k = 0 always | D |
| **KJ-S3** | P non-increasing and continuous, H2′ not assumed: F is ∅, D, or D ∩ (−∞, x) with x ∈ D, P(x) = R², x the first point outside F | C |
| KJ-S4 | for non-increasing P ≥ 0: all failure sets with R² > 0 are relatively open **iff** P is right-continuous | D |
| KJ-S5 | thresholds: F = ∅ iff sup P ≤ R²; F = D iff R² < inf P, or R² = inf P unattained | C of Theorem 2.4's end rule |
| KJ-S6 | the limits L± of H2′ exist for every bounded non-increasing P | D |
| KJ-S7 | equality and plateaus: {P ≥ R²} is ∅, D or D ∩ (−∞, x]; F leaves out the whole plateau at height R² | C |

### Question 2: endpoints

| ID | Statement | Src |
|---|---|---|
| **KJ-E1** | lower case for (a,b), [a,b), (a,b], [a,b], (a,∞), [a,∞), (−∞,b), (−∞,b], ℝ: F = ∅, D, or the listed segment with its left end as in D and an open right end x | C |
| **KJ-E2** | upper case for the same nine | C |
| KJ-E3 | every listed segment occurs, for every x ∈ D | D |
| KJ-E4 | on an open interval, "component bounded away from both ends" and "points of D∖F on both sides" are the same | C |

### Question 3: phase

| ID | Statement | Src |
|---|---|---|
| **KJ-C1** | cyclostationary with period T ⇒ P(θ, t + T) = P(θ, t); stationary ⇒ P(θ, t) free of t | D |
| **KJ-C2** | for each fixed t, Corollary 7.3 for θ ↦ P(θ, t) | T ("pointwise in t") |
| **KJ-C3** | worst phase sup_t P(θ, t): non-increasing; its failure set is the union of the pointwise ones; Corollary 7.3 with continuity asked pointwise only | D |
| KJ-C4 | best phase inf_t P(θ, t): non-increasing | D |
| **KJ-C5** | the average over one fixed time window is non-increasing | T for 7.14, D |
| KJ-C6 | t ↦ P(θ, t) is measurable when t ↦ z_t is mean-square continuous, so the averages exist | D |
| **KJ-C7** | the average over the sweep's **own** period T(θ), which may vary with θ, is non-increasing | D |
| KJ-C8 | continuity of the average in θ, from continuity at almost every phase | D |

Registered in advance as **additional assumptions**: pointwise results, none; worst phase, a bound on P in t (automatic for a bounded variance of z_t); averages, measurability in t (KJ-C6 supplies it) and the same bound; own-period averages, cyclostationarity of each θ. An error read at a fixed fraction of a period that varies with θ is expected to fail (NC-J08).

## 5. Classification and acceptance, fixed in advance

- **Corollary 7.3 PROVED**: KJ-O3 and KJ-O4 are theorems whose hypotheses are Definition 7.1 for all pairs, square integrability of the target and, for the open right end, continuity of P.
- **H2′ REDUNDANT**: KJ-O3 holds without it, and NC-J01 shows a causally ordered sweep with continuous P that violates it. **NEEDED** or **UNDECIDED** otherwise.
- **Endpoints CLASSIFIED**: KJ-E1 and KJ-E2 proved for all nine types.
- **Phase**: a separate verdict for each metric, naming its assumptions.

Developer-side acceptance: every row proved with `propext`, `Classical.choice`, `Quot.sound` only; every control behaves as registered; `leanchecker` passes on every module; OxiLean and Nanoda verify every exported record and agree; every registered statement is identical in the comparison of section 8; earlier work is unchanged and every published manifest verifies. Acceptance itself is Dan Hawkley's independent VPS run.

## 6. Premises that remain

That a physical sweep satisfies Definition 7.1, and that P is continuous where an open right end is claimed. Continuity of P along a given sweep belongs to that sweep's model.

## 7. Controls, registered before the proofs

| ID | Altered | Witness |
|---|---|---|
| NC-J01 | "H2′ follows from the other hypotheses" | a causally ordered sweep on (0, ∞) with continuous P and infinitely many plateaus separated by strict descents |
| NC-J02 | continuity dropped, openness kept | a causally ordered sweep on (0, 1) with F = (0, ½] |
| NC-J03 | "(θ₋, x)" on a domain with its left end | D = [0, 1): F = [0, x) equals no (0, y) |
| NC-J04 | P ≥ R² for P > R² | a closed right end; on a plateau at height R² the two sets differ by the plateau |
| NC-J05 | causality (Counterexample 7.12) | observation with a unit delay used at random: every pair is ordered both ways by whole paths, P is continuous, and F is a window |
| NC-J06 | U independent of s alone | every pair ordered both ways, P continuous, F a window |
| NC-J07 | separate laws for the joint law | the same |
| NC-J08 | error read at a fixed fraction of each sweep's own period | θ₁ ⪯c θ₂ and the reading is smaller at θ₁ |
| NC-J09 | order of the averages for the causal order | averages ordered, neither θ₁ ⪯c θ₂ nor θ₂ ⪯c θ₁ (compare Proposition 7.16) |
| NC-J10 | best phase in place of worst phase in KJ-C3 | P(θ, t) non-increasing and continuous in θ for every t, F of the infimum not open |
| NC-J11 | order on the whole domain | the printed latency curve P(d(θ)), d(θ) = θe^{−θ}: ordered on each side of θ = 1, a window for σ⋆² < R² < P(1/e). The formula of Proposition 7.11 is taken as printed |

Positive control PC-J: a strict causally ordered sweep on (0, 1) with F = (0, x).

Joint independence against *pairwise* independence, and joint laws against laws at single times, are already refuted in 003 (`ncG01`, `ncG04`, `ncG05`).

Scripts that must fail: FS01 a true target with a failing script; FS02 KJ-S3 with the continuity hypothesis withheld; FS03 KJ-O3 with whole-path garbling offered for causal garbling; AX01 `sorry`; AX02 a new axiom.

## 8. Verification plan

1. Lean 4.37.0, Mathlib `b19a33db`, accepted packages by path; axiom audit; `leanchecker`, one module per process; admitted challenge file, statement comparison, a wrong challenge.
2. Independent computation (Python 3.10 standard library, no shared code): exact enumeration of finite processes with random nonlinear causal garblings, errors at every time; exhaustive classification of non-increasing sequences on all endpoint types; incommensurable periods; the sampled models of §6.3 and §7.5 as cyclostationary examples; every control.
3. Exports replayed by OxiLean 0.1.7 and pinned Nanoda in separate processes.
4. Developer reproduction from a clean clone; evidence sealed with SHA-256 manifests; failed attempts kept. RLT SDK workspace, statement digests and RLT-RV: NOT_RUN, deferred by agreement. Stop at Dan Hawkley's independent VPS acceptance.

Outside: Corollary 7.4, Theorems 7.8, 7.9 and 7.15, proofs of Propositions 3.5 and 7.11.

## Changes after registration

None at registration.

No target, premise, classification rule or control was removed or weakened.

1. **Statements per row.** The 25 rows are 30 Lean statements. KJ-C2 is the combined theorem `corollary_7_3_cyclostationary`, which covers fixed time, worst phase, best phase and own-period average at once; KJ-C7 adds the comparison of two periodic curves on which it rests.
2. **KJ-S6** is stated for a bounded open interval and for ℝ, the two kinds of end.
3. **KJ-S7**, first half, is stated for non-increasing curves.
4. **KJ-O5** claims the class of the precision sweep, which follows from the order alone. Its open right end rests on continuity of P(Π); that comes from the formula of Proposition 3.5, outside this work.
5. **KJ-C6 and KJ-C2** ask that the observations available at t grow with t (`Monotone A`), as they do for (≤ t) and (< t).
6. **Spaces.** Signal, observation and probability spaces are of Lean's lowest universe `Type`. The domain of Definition 7.1 allows any index set for observations with a preorder.
7. **NC-J05** uses fair bits at integer times and a unit delay chosen by a coin, so that the error is exact; Proposition 7.11's own error formula enters as a premise in NC-J11 only.
8. **NC-J03, J04 and J10** are statements about curves. By KJ-O6 every non-increasing curve with values in [0, 1], hence those of NC-J03 and NC-J04, is the error of a causally ordered sweep up to the variance of the signal. NC-J10 is claimed for curves only.
9. **Independent program.** NC-J01 is examined with an exact rational staircase in place of the sine staircase of the Lean proof.

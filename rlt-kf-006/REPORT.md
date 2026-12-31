# RLT-KF-006 report: Corollary 7.3

30 December 2026. Implementer: Claude, for Dan Hawkley.

| Commit | Role |
|---|---|
| `c1abcf0cfab584c4824de8ab20643947c962e38e` | author-confirmed 005 baseline |
| `e324f84fb62dd5253343b451973a08fb18d40cb6` | registration, before any proof |
| `16bc82e9c3cc003510b70d21fec5bd9dd3d33e0e` | proofs, controls, checks: **the source to reproduce** |

## Result

**Corollary 7.3: PROVED** for every sweep ordered by Definition 7.1, with arbitrary (nonlinear) causal garblings. No operator class, spectrum, Gaussian law or positivity of S_s enters. Causality, joint independence and joint laws are kept, and each is shown to be needed.

### Answers to the author's three questions

1. **C2′ (printed H2′) is redundant.** The corollary holds without it. It is also a real restriction: a causally ordered sweep with continuous error and infinitely many plateaus violates it. Continuity itself does less than printed. The classes and the exclusion of windows follow from the order alone; continuity makes the right end open. A plateau at the height of the tolerance lies outside the failure set.
2. **Endpoints.** For continuous P on any interval D the failure set is empty, D, or D ∩ (−∞, x) with P(x) = R². With a left end this is [θ₋, x), as John noted. If D contains its right end, D without that point also occurs. All nine types of interval are proved, in both orders; every form occurs.
3. **Cyclostationary sweeps.** The metric matters.

| Metric | Verdict | Added assumptions |
|---|---|---|
| error at a fixed common time | holds | none |
| worst phase | holds, open right end included | variance of the signal bounded in time |
| best phase | order and classes hold; the open right end can fail | none |
| average over the sweep's own period, which may vary with θ | holds | cyclostationary; signal continuous in mean square, variance bounded |
| error at a fixed fraction of a varying period | **fails** | |

By the rules fixed before the proofs (registration, section 5) these are: Corollary 7.3 PROVED, H2′ REDUNDANT, endpoints CLASSIFIED. The classification is about the mathematical model. John Holder's reading of the [questions](AUTHOR_QUESTIONS.md) is pending.

## Printed, corrected, derived

- **Printed and proved**: P non-increasing; initial segments; the classes; no windows, two rays or mixed classes; the reverse ordering; Theorem 7.2 pointwise in t; the precision sweep as an instance.
- **Corrected formulations**: H2′ removed; (θ₋, x) replaced by D ∩ (−∞, x); the end rule at equality stated with "attained".
- **Derived here**: classes without continuity; openness ⇔ right-continuity; worst phase, own-period averages, measurability of the error in time; **every** non-increasing curve between 0 and the variance is the error of a causally ordered sweep.

## Verification

Independent VPS clean replay (Dan Hawkley, December 30, 2026 Mountain Time; timestamp December 31 UTC): **24/24 PASS, scope engines**, pinned source `16bc82e9c3cc003510b70d21fec5bd9dd3d33e0e`, zero local changes. [Sealed VPS evidence](https://github.com/thinkthoughts/Bounded-Failure-Window/tree/374d0420c3cff217c5752306ce6e7c77db8d18ef/rlt-kf-006/evidence/vps-acceptance); all 56 published file hashes independently checked against the manifest. Manifest SHA-256: `108bb8436a9cb05b0f54ca192b3389cee9cd9fe2ff29840a732dfc31965ebce9`. Author reading of the twelve questions remains pending; full SDK/RV is NOT_RUN/deferred. Physical validation is outside this result.

Developer clean clone of `16bc82e`, Python 3.10.20: **24 of 24 steps PASS** ([`evidence/run-16bc82e`](evidence/run-16bc82e)).

| Check | Outcome |
|---|---|
| Lean 4.37.0, Mathlib `b19a33db` | builds; 229 constants, 73 theorems audited, only `propext`, `Classical.choice`, `Quot.sound`; `leanchecker` passes on all 7 modules |
| Registered statements | 30, for 25 rows |
| Controls | NC-J01 to NC-J11 proved in Lean as counterexamples; one strict instance |
| Scripts that must fail | 5 of 5 fail for the registered reason |
| Independent program | 540 error curves along random nonlinear causal garblings, exact: none rises, every failure set an initial segment; garblings that look ahead break the order in 60 of 60 cases; 3,888 curve, endpoint and tolerance combinations; 400 pairs of periods; the thesis' sampled models; every control: PASS |
| OxiLean 0.1.7 | proofs 56,126 records, controls 42,210: all verified |
| Nanoda (pinned) | proofs 58,260, controls 44,148: all verified; it agrees with OxiLean on every common record |
| Statement correspondence (OxiLean) | 30 of 30 identical to the challenge; the statement with an upper segment refused; the admitted file refused for `sorryAx` |
| Earlier work | every file of the baseline unchanged; every published `SHA256SUMS` verifies (step 01) |

Finite computations support the statements; the proofs establish them. All checkers read terms or exports from one Lean elaboration, and OxiLean and Nanoda read the same export files.

## Failed attempts and deviations

The clean run passed at the first attempt. The first engine replay, before the implementation commit, **failed** one comparison: an anonymous binder in `every_form_occurs` carried the module name into the export. The binder was named and all 30 statements then matched; the failed log is kept in [`evidence/failed-comparison`](evidence/failed-comparison). While it was written, the independent program failed twice in its own checks: a coverage threshold (1,000 plateau cases asked, 624 in the grid), and a floating-point staircase that jumped at whole turns; the second is now exact. Neither concerned a registered statement. Proof scripts needed ordinary repairs. The nine notes at the end of `REGISTRATION.md` list every difference between registration and implementation; no target, premise, rule or control was removed or weakened.

## Open

- **Independent VPS acceptance: PASS (24/24, engine scope)** (Dan Hawkley; sealed published evidence above).
- **Author reading: pending** (John Holder, twelve questions).
- **RLT SDK workspace, RLT statement digests, RLT-RV: NOT_RUN**, deferred by agreement and non-blocking. `rlt/` holds untested registrations.
- **Premises**: a physical sweep satisfies Definition 7.1; continuity of P along a given sweep; the printed formula of Proposition 7.11 in control NC-J11.
- **Outside**: Corollary 7.4, Theorems 7.8, 7.9 and 7.15, proofs of Propositions 3.5 and 7.11.

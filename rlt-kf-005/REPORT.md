# RLT-KF-005 report: Proposition 7.5(2)

27 December 2026. Implementer: Claude, for Dan Hawkley.

| Commit | Role |
|---|---|
| `6275799081a47c16311564e3f70a25031fc807de` | accepted baseline |
| `7debff1605e4dfbbe80bbfbff45cb682cdb8c057` | registration, before any proof |
| `14f6807d79a0d7ab415790fff9c4e69db67d0e47` | proofs, controls, checks: **the source to reproduce** |
| `5044eb3a2e40a22ced63bf74598361061cd99271` | independent VPS evidence publication |

## Result

**Proposition 7.5(2): PROVED, for impulse responses that are finite signed measures.** Let S_s > 0 almost everywhere, Y′ = h ∗ Y_θ₂ + n with n independent of (s, Y_θ₂), and let (s, Y′) have the joint law of (s, Y_θ₁). Then

1. h = δ;
2. S_n = S_θ₁ − S_θ₂ almost everywhere;
3. S_θ₁ − S_θ₂ ≥ 0 almost everywhere.

By the rule fixed before the proofs (registration, section 5) this is PROVED. The classification is about the mathematical model. John Holder's reading of the [questions](AUTHOR_QUESTIONS.md) is pending.

### H = 1 and h = δ are two statements

| Class of filter | Conclusion 1 |
|---|---|
| finite signed measures (δ, integrable kernels, delays, echoes) | h = δ |
| transfer functions | H = 1 almost everywhere; the filter is the identity |
| all linear operators on Y_θ₂, time-varying ones included | the operator is the identity |

The spectral argument ends at "H = 1 almost everywhere". For finite measures, H is continuous and determines h; that closes the step to h = δ. "h = δ" for impulse responses outside this class is outside the claim.

## Printed, derived, remaining

- **Printed and proved**: the cross-spectrum H·S_s, its equality with S_s, H = 1, the balance of the spectra, the noise spectrum, its sign.
- **Derived here**: H = 1 on {S_s > 0} for every signal; the identity for all linear operators; Gaussianity, stationarity and density of n as conclusions; causality as a conclusion; the equivalence "such a garbling exists ⇔ S_θ₁ ≥ S_θ₂".
- **Remaining premises**: a physical signal or channel follows the model; class M is what "impulse response" means.

## Findings for the author

1. **Causality is used nowhere**, and time invariance only to speak of H. Causality follows.
2. **"n independent" has two parts.** Independence of s gives H = 1; independence of Y_θ₂ gives S_n. With the first alone, n = −2η_θ₂ is a counterexample.
3. **The class of h needs a name** for "h = δ" to be a statement.
4. **S_s > 0 is needed almost everywhere in this generality.** With a signal confined to a band, the filter is free outside it. The filter in that control is noncausal; the author questions add a classical remark (outside the Lean proof) on causal h.

## Verification

**Independent VPS acceptance: 24/24 PASS (engine scope).** Clean source `14f6807d79a0d7ab415790fff9c4e69db67d0e47`, Python 3.10.12, exit 0, no local changes. [Published VPS evidence](https://github.com/thinkthoughts/Bounded-Failure-Window/tree/5044eb3a2e40a22ced63bf74598361061cd99271/rlt-kf-005/evidence/vps-acceptance): all 56 listed file hashes and the manifest were checked against the published repository bytes. Manifest SHA-256: `47506dafea50b6566938f426bfc95d19ba6d04bf1763155f33a7d17419b8af1f`. Author correspondence remains pending; full SDK workspace, RLT statement digests and RLT-RV remain NOT_RUN/deferred. No physical validation or RV reconciliation is claimed.

Developer clean clone of `14f6807`, Python 3.10.20: **24 of 24 steps PASS** ([`evidence/run-14f6807`](evidence/run-14f6807)).

| Check | Outcome |
|---|---|
| Lean 4.37.0, Mathlib `b19a33db` | builds; 243 constants, 126 theorems audited, only `propext`, `Classical.choice`, `Quot.sound`; `leanchecker` passes on all 7 modules |
| Registered statements | 17, for 16 rows |
| Controls | NC-I01 to NC-I07 refuted in Lean; one strict instance |
| Scripts that must fail | 5 of 5 fail for the registered reason |
| Independent program | the cross-covariance equation solved exactly on cyclic time for 11 signals: G = 1 is the only solution exactly when the spectrum has no zero; impulses at integer delays; time against frequency domain in continuous time; every control: PASS |
| OxiLean 0.1.7 | proofs 56,440 records, controls 61,308: all verified |
| Nanoda (pinned) | proofs 58,590, controls 63,588: all verified; it agrees with OxiLean on every common record |
| Statement correspondence (OxiLean) | 17 of 17 identical to the challenge; the reversed difference refused; the admitted file refused for `sorryAx` |
| Earlier work | every file of the baseline unchanged; every published `SHA256SUMS` verifies (step 01) |

Finite computations support the statements; the proofs establish them. All checkers read terms or exports from one Lean elaboration, and OxiLean and Nanoda read the same export files.

## Failed attempts and deviations

This was the first clean run and it passed, as did the engine replay before it. Proof scripts needed ordinary repairs while they were written. The seven notes at the end of `REGISTRATION.md` list every difference between registration and implementation; no target, premise, rule or control was removed or weakened.

## Open

- **Independent VPS acceptance: PASS (24/24 engine-scope stages)** (Dan Hawkley); sealed evidence published.
- **Author reading: pending** (John Holder, twelve questions).
- **RLT SDK workspace, RLT statement digests, RLT-RV: NOT_RUN**, deferred by agreement. `rlt/` holds untested registrations.
- **Outside**: Corollaries 7.3 and 7.4, Theorems 7.8 and 7.9, nonlinear garblings beyond Theorem 7.6, non-Gaussian noise.

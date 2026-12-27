# RLT-KF-004 report: Theorem 7.6

24 December 2026. Implementer: Claude, for Dan Hawkley.

| Commit | Role |
|---|---|
| `261cabeddfa797a8f4319851a5c82b875e451247` | accepted baseline |
| `70e81691ac290036d6fce03fe184c63e1d59ad9c` | registration: dependency graph, model, targets, classification rule, controls; before any proof |
| `f5face0ebab66479cbc477f6c281b987c790270e` | proofs, controls, checks: **the source to reproduce** |
| `5abd5615191181bc48d4fb70aab4ddac0659da13` | independent VPS evidence publication (28/28 engine scope) |

## Result

**Theorem 7.6: PROVED, for the model registered in [`REGISTRATION.md`](REGISTRATION.md), section 3.** For one stationary Gaussian signal with S_s > 0 almost everywhere, observed in independent stationary Gaussian noises of densities S_θ₁ and S_θ₂, these are equivalent:

- (i) θ₁ ⪯c θ₂ by some causal garbling;
- (ii) S_θ₁ ≥ S_θ₂ almost everywhere;
- (iii) θ₁ ⪯c θ₂ by adding independent stationary Gaussian noise;
- (iv) Y_θ₁ is a garbling of Y_θ₂ as whole paths.

The theorem's hypotheses are the two models and S_s > 0 a.e. The linear conditional mean, the smoothing error formula, the laws of the garblings and the existence of the added noise are all proved. The model itself is proved to exist for every Ornstein–Uhlenbeck signal and every admissible noise density. By the rule fixed before the proofs (section 5) this is PROVED.

The classification is about the mathematical model. John Holder accepted all twelve readings: [unchanged questions](AUTHOR_QUESTIONS.md) and [recipient-relayed author reading](AUTHOR_READING.md). RLT-RV reconciliation is deferred.

## The dependency graph, discharged

| Arrow | What was open | How it is closed | Lean |
|---|---|---|---|
| (ii) ⇒ (iii) | existence of the added noise; joint **process** law of the sum | a Gaussian noise family is built for every admissible density; covariances fix the joint law | `exists_noise`, `Model.jointLaw_eq`, `additive_of_dominates` |
| (iii) ⇒ (i) | the garbling property | U is the added noise | `AdditiveLE.causal` |
| (i) ⇒ (iv) | proved in 003 | imported | `CausalLE.path` |
| (iv) ⇒ (ii) | linear conditional mean; error formula; localisation | orthogonal projection of Gaussian families; error ∫\|ĝ\|² S_sS_θ/(S_s + S_θ) dω/2π; density of trigonometric polynomials | `exists_comb_le_mse`, `smoothing_error_formula`, `dominates_of_path` |
| (i) ⇒ (ii), printed alternative | the limit t → ∞ | Lévy's theorem and Fatou's lemma | `past_error_tendsto`, `dominates_of_causal_levy` |

Lemma 7.6a, the garbling definitions and the error functional are the accepted 003 declarations, imported. The signal and noise are tied to 001D at process level: the stationary hidden state has this signal's law on [0, ∞) (`hidden_law`), and Brownian increments are noise of constant density 1/Π (`brownian_is_white`).

Two printed consequences follow: P(θ₂) ≤ P(θ₁) at every t (`filtering_error_le`), and the precision sweep is ordered iff Π₁ ≤ Π₂ (`precision_ordered`, Proposition 7.7(a)).

## Printed and derived

- **Printed and proved**: every arrow, the smoothing error formula for Z = ∫g s, the monotone map, the Lévy paragraph.
- **Same conclusion, other route**: the localisation in frequency. The print concentrates |ĝ|² at Lebesgue points; the Lean proof uses density in L²(S_s dω).
- **Derived**: existence of signal, noise and model; uniqueness of laws; links to 001D.

## Findings for the author

1. **Noise class.** The proof of (ii) ⇒ (iii) needs densities with ∫S/(1 + ω²) < ∞. "White plus an ordinary coloured part" is too small a class: for S_θ₁ = 1, S_θ₂ = ½·1_{[−1,1]} the added noise falls outside it.
2. **Causal past on the whole line** has to be read through increments.
3. **U may need a larger probability space** than the one of (s, Y_θ₂).
4. **S_s > 0 is used once**, in (iv) ⇒ (ii); there it is needed (NC-E01).
5. **Scope note.** S_θ is a general spectral density here because the printed theorem says so. The 001D relay stays white, and no filter for coloured noise is derived.

## Verification

Developer clean clone of `f5face0`, Python 3.10.12: **28 of 28 steps PASS** ([`evidence/run-f5face0`](evidence/run-f5face0)).

| Check | Outcome |
|---|---|
| Lean 4.37.0, Mathlib `b19a33db` | builds; 358 constants, 177 theorems audited, only `propext`, `Classical.choice`, `Quot.sound`; `leanchecker` passes on all 11 modules |
| Registered statements | 28, for 22 rows |
| Controls | NC-E01 to NC-E07 refuted in Lean; one strict instance |
| Scripts that must fail | 5 of 5 fail for the registered reason |
| Independent program | 3,645 of 3,645 exact cases of the error formula on cyclic time; 729 of 729 spectrum pairs; continuous-time errors converge to the formula for white and Ornstein–Uhlenbeck noise; every control: PASS |
| OxiLean 0.1.7 | proofs 62,445 records, controls 61,706: all verified |
| Nanoda (pinned) | proofs 64,737, controls 63,978: all verified; it agrees with OxiLean on every common record |
| Statement correspondence (OxiLean) | 28 of 28 identical to the challenge; the reversed inequality refused; the admitted file refused for `sorryAx` |
| Earlier work | every file of the baseline unchanged; every published `SHA256SUMS` verifies (step 01) |

Finite computations support the statements; the proofs establish them. All checkers read terms or exports from one Lean elaboration, and OxiLean and Nanoda read the same export files.

## Failed attempts and deviations

This was the first clean run and the first engine replay; both passed. Proof scripts needed ordinary repairs while they were written. The seven notes at the end of `REGISTRATION.md` list every difference between registration and implementation; no target, premise, rule or control was removed or weakened.

## Open

- **RLT SDK workspace, RLT statement digests, RLT-RV: NOT_RUN**, deferred by agreement. `rlt/` holds untested registrations. The original requirements matrices are unchanged.
- **Unverified premises**: that a physical signal, sensor or sweep follows the model.
- **Outside**: Proposition 3.5, Proposition 7.5(2), Corollaries 7.3 and 7.4, Theorems 7.8 and 7.9, time-varying gains, non-Gaussian noise.

## Independent VPS acceptance

**Independent VPS acceptance: 28/28 PASS (engine scope).** A separate clean VPS replay of `f5face0ebab66479cbc477f6c281b987c790270e` exited 0 with no local changes. The sealed [VPS evidence](https://github.com/thinkthoughts/Bounded-Failure-Window/tree/5abd5615191181bc48d4fb70aab4ddac0659da13/rlt-kf-004/evidence/vps-acceptance) was published at `5abd5615191181bc48d4fb70aab4ddac0659da13`; all 64 listed file digests and the manifest were independently checked against the published copies. Manifest SHA-256: `17731da0d42f94b609b9154b8be595e49177fe124f3ad7eb66016229362c0a00`.

Theorem 7.6 is proved for the registered Gaussian model; all twelve author-correspondence readings are accepted ([recipient-relayed record](AUTHOR_READING.md), December 27, 2026). Full RLT SDK workspace, RLT statement digests and RLT-RV remain NOT_RUN (deferred by agreement). This is not an RV-reconciled result or physical validation. Earlier sealed evidence and requirements matrices are unchanged.

To reproduce the engine-scope run again, use the command below and verify the resulting evidence manifest separately.

About 25 to 35 minutes on two cores, about 12 GB of disk and 6 GB of free memory, Python 3.10 or later. The backend paths default to those of the earlier acceptances.

```sh
( set -euo pipefail; export RLT_SDK_PYTHON="${RLT_SDK_PYTHON:-$HOME/.local/share/rlt-sdk-dev3/venv/bin/python}" RLT_SDK_OXILEAN_VERIFY="${RLT_SDK_OXILEAN_VERIFY:-$HOME/.local/share/rlt-backends/oxilean/oxilean-verify}" RLT_SDK_NANODA_PERDECL="${RLT_SDK_NANODA_PERDECL:-$HOME/rlt-sdk-003-acceptance.Oedt2K/nanoda-pinned/rlt-oxi-nanoda-perdecl}"; for f in "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL"; do test -x "$f" || { echo "missing backend: $f"; exit 2; }; done; W=$(mktemp -d "$HOME/kf004-acceptance.XXXXXX"); cd "$W"; git clone -q --branch rlt-kf-004 https://github.com/thinkthoughts/Bounded-Failure-Window src; git -C src -c advice.detachedHead=false checkout -q --detach f5face0ebab66479cbc477f6c281b987c790270e; git -C src rev-parse HEAD > source-commit.txt; date -u > timestamp-utc.txt; { uname -a; python3 -V; free -g; } > environment.txt; sha256sum "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL" > backend-sha256.txt; rc=0; python3 src/rlt-kf-004/scripts/reproduce.py "$W/run" 2>&1 | tee run.log || rc=$?; find source-commit.txt timestamp-utc.txt environment.txt backend-sha256.txt run.log run/summary.json run/backends.json run/engine-replay.json run/logs -type f 2>/dev/null | sort | xargs sha256sum > SHA256SUMS || true; echo "exit $rc; source $(cat source-commit.txt); evidence in $W"; exit $rc )
```

Accept when all of these hold:

1. the log shows 28 steps PASS;
2. its last line reads `REPRODUCTION PASS (scope engines, commit f5face0ebab6, 0 local changes)`;
3. the closing line begins `exit 0`.

The original developer report and its sealed evidence follow the source commit and change neither proofs nor scripts. The subsequent independent VPS evidence publication and this documentation update likewise leave them unchanged.

## Agreed next research order

Proposition 7.5(2), then Corollary 7.3, then a joint decision on SDK/RV integration, followed by Corollary 7.4 and sharpness results 7.8–7.9. These are planned stages, not proved results of 004. See [author reading](AUTHOR_READING.md).

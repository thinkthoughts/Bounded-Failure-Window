# RLT-KF-001D report: Proposition 3.1 as a statement about the stochastic relay

24 December 2026. Implementer: Claude, for Dan Hawkley. Source commit of the recorded run: `ce86756ec8dd26fa246c61ebdeeb20c68a42332b`. Registration commit, before any proof: `f0d3f899d9314918c1aaed74a954698866637f18`.

> **Added in R1, 24 December 2026.** This report describes the developer run at `ce86756`, on Python 3.13. The independent VPS run at `ce86756` ended **FAIL, 22 of 23**, for a Python 3.10 incompatibility in one checking script (KF-001D-F01); a **separate** supplementary digest check passed 4 of 4. The correction and the current acceptance command are in [`r1/REPORT.md`](r1/REPORT.md); the command at the end of this page is kept as the record of the first run.

> **Corrected independent VPS acceptance (24 December 2026): PASS, 25/25 stages (engine scope).** The clean replay of `09b70521d095ba5209a862dad1d1571f3184f81c` used Python 3.10.12; no local changes. Lean, leanchecker, direct OxiLean and pinned Nanoda replay passed, including export-registration and regression checks. [Sealed VPS evidence](https://github.com/thinkthoughts/Bounded-Failure-Window/tree/835c0b337d1aea51b33b380bcdbadb93bf812fff/rlt-kf-001d-stochastic/evidence/r1-vps-acceptance) at publication commit `835c0b337d1aea51b33b380bcdbadb93bf812fff`; [SHA256SUMS](https://github.com/thinkthoughts/Bounded-Failure-Window/blob/835c0b337d1aea51b33b380bcdbadb93bf812fff/rlt-kf-001d-stochastic/evidence/r1-vps-acceptance/SHA256SUMS) (58/58 published artifact hashes independently matched, manifest SHA-256 `922cfd26f6bddb0260e35cb0ad6792601d946b001c4796bb79ab2343e9024aec`). This artifact check is not another computational replay. The original [22/23 FAIL record](https://github.com/thinkthoughts/Bounded-Failure-Window/tree/76c22b9ed40dcb89e796600d86cd87ac2100e85d/rlt-kf-001d-stochastic/evidence/vps-acceptance) and separate 4/4 supplementary digest PASS remain unchanged. Author correspondence accepted (all ten readings; [recipient-relayed summary](AUTHOR_READING.md)); full SDK workspace, RLT statement digests and RLT-RV are deferred/NOT_RUN. The original KF-R09 requirements matrix remains UNRESOLVED pending reconciliation; the separate mathematical classification is proved for the registered M1–M7 model, with stationary law at a single time. Theorem 7.6 and physical correspondence are not established.

## Result

**KF-R09: PROVED, for the stated model.** From a hidden Ornstein–Uhlenbeck state, its integrated noisy observation and a constant-gain filter, all driven by two independent Brownian motions, Lean derives the error equation, its finite-time law, its one stationary law N(0, σ²), and

σ² = [Σ + G²/(2Π)]/(λ + G).

No variance, solution formula, error covariance or existence of the noise is assumed. The classification follows the rule fixed before the proofs (`REGISTRATION.md`, section 4), which also asked for a proof that the model exists.

This is a statement about the mathematical model under premises M1 to M7 of [`MODEL_CORRESPONDENCE.md`](MODEL_CORRESPONDENCE.md). The sealed 001 matrices keep UNRESOLVED until an RLT-RV reconciliation. John Holder accepted all ten [author readings](AUTHOR_READING.md), including the sign, independent driving noises and the floor-limit condition G²/Π → 0 alongside G → 0. The original [questions](AUTHOR_QUESTIONS.md) remain unchanged.

## The ten items

Write a = λ + G and D = G²/Π + 2Σ. Here x = ŝ − s.

| # | Item | Outcome | Lean |
|---|---|---|---|
| 1 | Error dynamics | x(t) = x₀ − a∫₀ᵗx + (G/√Π)W_s(t) − √(2Σ)W_p(t). The printed plus sign holds with −W_p, again a Brownian motion | `error_equation`, `error_equation_printed` |
| 2 | Combined noise | covariance D·min(s,t); with correlation ρ a cross term ∓2ρG√(2Σ/Π) appears | `driving_errorNoise`, `driving_of_cross` |
| 3 | Solution | e^{−at}x₀ + m(t) − a∫₀ᵗe^{−a(t−u)}m(u)du, the only continuous one, for every real a | `mild_isSol`, `IsSol.eq_mild` |
| 4 | Finite time | mean e^{−at}𝔼x₀; variance e^{−2at}Var x₀ + D(1 − e^{−2at})/(2a) | `mean_solution`, `error_variance` |
| 5 | Initial value | its influence decays like e^{−at}; every initial law converges to the same limit | `IsSol.sub_eq`, `tendsto_law` |
| 6 | Stationary law | exists and is unique among all laws on ℝ, with no moment assumption. For a ≤ 0 and D > 0 there is none | `stationary_exists`, `stationary_unique`, `no_stationary` |
| 7 | Its variance | D/(2a) | the same |
| 8 | Printed formula | D/(2a) = [Σ + G²/(2Π)]/(λ + G) | `proposition_3_1`, `stationary_variance` |
| 9 | Floor and limits | G = 0 gives F = Σ/λ; Π → 0 gives F; Π → ∞ gives Σ/(λ + G∞) < F | `uncorrected_floor`, `tendsto_variance_floor`, `tendsto_variance_high` |
| 10 | Link to 001 | written with the accepted definition `RLT.KF001.variance`, imported and never copied; equal to F·𝒱(ν, q), and to σ⋆² at G⋆ | `stationary_variance_normal_form`, `stationary_variance_gStar` |

**Scope of "stationary"**: the law at one time, constant in t. Joint laws at several times are outside.

**Method.** The pinned Mathlib defines Brownian motion; it has no Itô integral and no proof that a continuous Brownian motion exists. The noise here is additive, so the equation is solved path by path, moments follow by Fubini, and Gaussian laws follow as limits of finite sums. Existence is proved by dyadic chaining (`exists_brownian`, `exists_relay`).

## Findings for the author

- **Independence of the two noises is needed and unprinted.** With one common noise, λ = G = Π = 1 and Σ = 1/2, the stationary variance is 0 and the formula gives 1/2.
- **Sign.** With x = ŝ − s the process noise enters with a minus. The variance is unaffected.
- **White noise** is read as Brownian increments, in line with the integrated observation accepted for 003. Pointwise values are refuted (NC-D07, NC-D08).

## Verification

Developer clean clone of `ce86756`: **23 of 23 steps PASS** ([`evidence/run-ce86756`](evidence/run-ce86756)).

| Check | Outcome |
|---|---|
| Lean 4.37.0, Mathlib `b19a33db` | builds; 244 constants, 129 theorems audited, only `propext`, `Classical.choice`, `Quot.sound`; `leanchecker` passes on all six modules |
| Registered statements | 28, for 22 rows |
| Controls | NC-D01 to NC-D08 refuted in Lean |
| Scripts that must fail | 5 of 5 fail for the registered reason |
| Independent program | 108 of 108 Lyapunov cases exact; finite-time variance within 1.3·10⁻²⁹ in 12 cases; Riemann sums converge at first order; 20,000 simulated paths within the registered tolerance; every control: PASS |
| OxiLean 0.1.7 | proofs 60,060 records, controls 58,698: all verified |
| Nanoda (pinned) | proofs 62,320, controls 60,942: all verified; it agrees with OxiLean on every common record |
| Statement correspondence (OxiLean) | 28 of 28 identical to the challenge; the wrong formula refused; the admitted file refused for `sorryAx` |

Finite computations support the statements; the proofs establish them. All checkers read terms or exports from one Lean elaboration, and OxiLean and Nanoda read the same export files.

## Failed attempts and deviations

- **First engine trial** (`evidence/failed-runs/engine-trial-1.log`): 27 of 28 statements matched the challenge. The difference was in generated names; naming one binder and moving one definition removed it.
- **First clean run**, `28af375` (`evidence/failed-runs/clean-run-1.log`): `leanchecker` was killed near 5.7 GB with six modules in one process. It now runs one module per process.
- All eight changes after registration are listed at the end of `REGISTRATION.md`. No target, premise, control or classification rule was removed or weakened.

## Open

- **RLT SDK workspace, RLT statement digests and RLT-RV: NOT_RUN**, deferred by agreement. `rlt/` holds the SDK registration, requirements and claims; they are untested against the SDK. The exports are about 450 MB, twice those of 003, whose reader needed about 6 GB for one.
- **Premises, unverified**: that any physical or simulated relay satisfies M1 to M7.
- **Outside**: optimality of G⋆ among filters, gains varying in time, coloured noise, joint laws in time, and the spectral steps of Theorem 7.6, which stays unverified.
- Every earlier file on the branch is unchanged (step 01).

## Original VPS acceptance command (historical)

For the corrected replay, use [`r1/REPORT.md`](r1/REPORT.md). The original run failed stage 14 under Python 3.10; its record is preserved above.

One command, about 35 minutes on two cores, about 12 GB of disk and 6 GB of free memory. The backend paths default to those of the earlier acceptances.

```sh
( set -euo pipefail; export RLT_SDK_PYTHON="${RLT_SDK_PYTHON:-$HOME/.local/share/rlt-sdk-dev3/venv/bin/python}" RLT_SDK_OXILEAN_VERIFY="${RLT_SDK_OXILEAN_VERIFY:-$HOME/.local/share/rlt-backends/oxilean/oxilean-verify}" RLT_SDK_NANODA_PERDECL="${RLT_SDK_NANODA_PERDECL:-$HOME/rlt-sdk-003-acceptance.Oedt2K/nanoda-pinned/rlt-oxi-nanoda-perdecl}"; for f in "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL"; do test -x "$f" || { echo "missing backend: $f"; exit 2; }; done; W=$(mktemp -d "$HOME/kf001d-acceptance.XXXXXX"); cd "$W"; git clone -q --branch rlt-kf-001d-stochastic https://github.com/thinkthoughts/Bounded-Failure-Window src; git -C src -c advice.detachedHead=false checkout -q --detach ce86756ec8dd26fa246c61ebdeeb20c68a42332b; git -C src rev-parse HEAD > source-commit.txt; date -u > timestamp-utc.txt; { uname -a; free -g; } > environment.txt; sha256sum "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL" > backend-sha256.txt; rc=0; python3 src/rlt-kf-001d-stochastic/scripts/reproduce.py "$W/run" 2>&1 | tee run.log || rc=$?; find source-commit.txt timestamp-utc.txt environment.txt backend-sha256.txt run.log run/summary.json run/backends.json run/engine-replay.json run/logs -type f 2>/dev/null | sort | xargs sha256sum > SHA256SUMS || true; echo "exit $rc; source $(cat source-commit.txt); evidence in $W"; exit $rc )
```

Accept when the last `REPRODUCTION` line reads `REPRODUCTION PASS (scope engines, commit ce86756ec8dd, 0 local changes)` with 23 steps PASS, and the closing line begins `exit 0`. The commit that adds this report and `evidence/` follows the recorded source commit and changes neither proofs nor scripts.

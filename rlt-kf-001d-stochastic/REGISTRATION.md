# RLT-KF-001D-STOCHASTIC registration: Proposition 3.1 and KF-R09

Registered **before** any proof or check of this stage was written. Changes are listed at the end with their reason; nothing above that list is edited after the first commit of this file.

- Authoritative source: the published v1.1 PDF, `thesis/Holder_2026_Shape_Classification_of_Failure-Sets.pdf` at `99ff3d16c88d8a65b24cc32129a87c2230d97be3`, SHA-256 `d5e9e884c262df1fe6f7f6ed5604887b41f1b1acd0bcbc9805520dac31ca45ea`. Secondary: `thesis/Thesis_Draft_full.md`, lines 304–314.
- Documentation baseline: `d2e68b4b247b2fd615e78ebad6392014fa357502` (003 author reading). Nothing at that commit is modified.
- Requirement addressed: **KF-R09** of `rlt-kf-001/rlt/requirements.json`, "Proposition 3.1 as a statement about the stochastic relay", UNRESOLVED in every sealed 001 matrix. Those matrices stay as they are.
- Decision that opens this stage: `rlt-kf-003/AUTHOR_READING.md`, items 7 (integrated observation) and 10 (derive the relay from the ground up; full SDK/RLT-RV integration deferred).
- Out of this stage: the remaining spectral arguments of Theorem 7.6, 002B, v1.2 revisions, a forced SDK workspace replay.

The model, its premises and their printed or added origin: [`MODEL_CORRESPONDENCE.md`](MODEL_CORRESPONDENCE.md), registered in the same commit.

## 1. The printed statement (PDF p. 24, printed p. 14)

> ẋ = −(λ + G) x + G ξ_s + ξ_sim,  σ² = [Σ + G²/(2Π)]/(λ + G)
>
> **Proposition 3.1 (stationary variance).** Here ξ_s is white noise of intensity 1/Π, and ξ_sim is white noise of intensity 2Σ. The stationary variance is the formula above. If G → 0 and G²/Π → 0 as Π → 0, σ² tends to the floor F = Σ/λ. If G → G∞ ∈ (0, ∞) as Π → ∞, it tends to the high-precision limit H = Σ/(λ + G∞) < F.

Printed around it: "without correction the state obeys dx = −λx dt + √(2Σ) dW, whose stationary variance is the floor F = Σ/λ"; "The equation is exactly the error equation of a constant-gain filter for a hidden Ornstein–Uhlenbeck state"; proof: "an Ornstein–Uhlenbeck process with rate λ_G = λ + G and noise intensity D = G²/Π + 2Σ. Its stationary variance is D/(2λ_G)".

## 2. Infrastructure found (Mathlib `b19a33db`), and the route chosen

| Needed | In Mathlib | Decision |
|---|---|---|
| Brownian motion | `IsPreBrownianReal` (finite-dimensional laws), `IsBrownianReal` (and almost surely continuous paths) | use as the definition of the noise |
| existence of a Brownian motion with continuous paths | absent: Kolmogorov extension gives the pre-Brownian process; the Kolmogorov–Chentsov step is only announced | **target KD-X1** |
| Itô or Wiener integral, stochastic differential equations | absent | **avoided**: the noise is additive, so the equation in integrated form is an ordinary integral equation for each path |
| Gaussian laws, characteristic functions, Lévy's continuity theorem, Fubini | present | use |

Route: (a) for a continuous driving path m, x(t) = x₀ − a∫₀ᵗx du + m(t) has exactly one continuous solution, x(t) = e^{−at}x₀ + m(t) − a∫₀ᵗe^{−a(t−u)}m(u) du; this is ∫₀ᵗe^{−a(t−u)}dm(u) integrated by parts, and needs no stochastic integral; (b) moments by Fubini from the covariance of the noise; (c) Gaussian law as a limit of finite linear combinations; (d) stationary law through characteristic functions.

## 3. Targets

**T** printed; **D** derived here. a = λ + G, D = G²/Π + 2Σ.

| ID | Statement | Src |
|---|---|---|
| KD-W1, W2 | for every real a and continuous m: the mild formula solves the integral equation; it is the only continuous solution | D |
| KD-W3 | the filter output at t depends on the integrated observation only through its values on [0, t] | D |
| KD-E1 | **error equation.** For the hidden state, integrated observation and constant-gain filter of section 2 of the model file, x = ŝ − s satisfies x(t) = x₀ − (λ+G)∫₀ᵗx + (G/√Π)W_s(t) − √(2Σ)W_p(t) | T ("exactly the error equation") |
| KD-E2 | the same with the printed signs: −W_p is again a Brownian motion independent of W_s | T |
| KD-N1 | covariance of the combined noise for cross-covariance ρ·min(s,t): (g² + c² + 2ρgc)·min(s,t) for the noise gW_s + cW_p | D |
| KD-N2 | independent sources: D·min(s,t) with D = G²/Π + 2Σ | T |
| KD-V1 | finite-time mean e^{−at}𝔼x₀ | D |
| KD-V2 | finite-time variance e^{−2at}Var x₀ + D(1 − e^{−2at})/(2a), for a ≠ 0, x₀ ∈ L² uncorrelated with the noise | D |
| KD-V3 | for a > 0: mean → 0, variance → D/(2a), whatever x₀ ∈ L² is; two solutions with the same noise differ by e^{−at}(x₀ − x₀′) | D |
| KD-L1 | law of x(t): the law of e^{−at}x₀ convolved with N(0, D(1 − e^{−2at})/(2a)), for x₀ independent of the noise, with no moment assumption | T ("an Ornstein–Uhlenbeck process") |
| KD-S1 | **existence**: N(0, D/(2a)) is stationary: if x₀ has this law, so has x(t) for every t | T |
| KD-S2 | **uniqueness**: for a > 0 an initial law kept for all t is N(0, D/(2a)); no moment is assumed | T |
| KD-S3 | for a > 0 and any initial law, x(t) converges in distribution to N(0, D/(2a)) | D |
| KD-F1 | D/(2a) = [Σ + G²/(2Π)]/(λ + G), written with the accepted definition `RLT.KF001.variance` | T |
| KD-F2 | **Proposition 3.1**: for the filter of the model file, the law of the error is constant in time iff it is N(0, `RLT.KF001.variance` λ Σ Π G); its variance is then that formula | T |
| KD-F3 | G = 0 (uncorrected): stationary variance F = `RLT.KF001.floorVar` | T |
| KD-F4, F5 | the two printed limits for a gain G(Π), and H < F | T |
| KD-F6 | the stationary variance of KD-F2 equals F·𝒱(ν, q) (001B) and, at G = G⋆, σ⋆² (001C) | D |
| KD-X1 | a Brownian motion with continuous paths exists | D |
| KD-X2 | for all parameters and every joint law of (s₀, ŝ₀), the whole model exists on some probability space | D |

**Scope of "stationary".** The law of x(t) at a single time, constant in t. Joint laws at several times, and a two-sided stationary version on ℝ, are outside the targets.

## 4. Classification rule for KF-R09, fixed in advance

- **PROVED**: KD-E1, V2, S1, S2, F1 and F2 are proved from Mathlib's Brownian motions and the premises of the model file, with no hypothesis on a stationary variance, a solution formula or the covariance of the error, **and** KD-X2 is proved, so that the theorem has instances.
- **CONDITIONALLY PROVED**: the same, with KD-X1 or KD-X2 or any other stochastic fact left as a premise.
- **INCOMPLETE**: otherwise.

In every case the classification is about the mathematical model. It is a proposal of this stage: the sealed 001 verdict UNRESOLVED changes only by a later RLT-RV reconciliation.

## 5. Controls, registered before the proofs

Refutations in Lean where the row says so; each is also recomputed by the independent program. If KD-X1 fails, the refutations that need a Brownian motion are stated for a given one.

| ID | Kind | Altered statement | Witness |
|---|---|---|---|
| NC-D01 | correlation | KD-F2 without independence of the two noises | W_s = W_p, λ = 1, G = 1, Π = 1, Σ = 1/2: the noises cancel in ŝ − s, stationary variance 0, formula 1/2 |
| NC-D02 | factor two | D/a in place of D/(2a); process intensity Σ in place of 2Σ | λ = Σ = Π = 1, G = 0: 2 and 1/2, formula 1 |
| NC-D03 | gain, precision | noise intensity G/Π, or G²Π, in place of G²/Π | G = 2, or Π = 2, others 1 |
| NC-D04 | stability | for a ≤ 0 and D > 0 a stationary law exists | every law on ℝ is refuted; the finite-time variance is unbounded |
| NC-D05 | initial variance | the finite-time variance equals D/(2a) for every x₀; the term e^{−2at}Var x₀ dropped | x₀ = 0, and x₀ of variance 1 |
| NC-D06 | initial condition | KD-V2 for x₀ correlated with the noise | x₀ = W(1), t = 1 |
| NC-D07 | white noise | the observation noise has a value at each time: difference quotients of W converge in L² | variance 1/h |
| NC-D08 | white noise | an ordinary jointly measurable process of bounded second moment has integrals with covariance min(s, t) | second moment of ∫₀ʰ at most C·h² against h |

Positive: KD-X2 supplies instances for all parameters.

Scripts that must fail (`controls/`): FS01 a true target with a failing script; FS02 KD-F2 without independence, with the registered proof; FS03 KD-S2 without a > 0; AX01 `sorry`; AX02 a new axiom.

## 6. Independent computation

Python standard library, importing no thesis, Lean or RLT code. Registered before running:

1. **Lyapunov, exact rationals.** The pair (s, ŝ) before any reduction to the error: solve AP + PAᵀ + Q = 0 for the 2×2 system and compare Var(ŝ − s) with the formula, on a grid of rational parameters with G ≥ 0.
2. **Finite time, high precision.** Moment equations of the pair integrated by Taylor series; Var(ŝ − s)(t) against KD-V2 at several t, and convergence to the formula.
3. **Exact Riemann sums.** The variance of the discretised mild formula, computed from min(s, t) alone, converges to KD-V2 with first-order error.
4. **Simulation** of the integrated model (hidden state, integrated observation, filter), fixed seed 20261224: 20,000 paths, step 1/200, λ = 1, Σ = 1, Π = 2, G = 1, s₀ = 0, ŝ₀ = 1; mean and variance of ŝ − s at t = 1/2, 1, 3 within 5 standard errors plus the first-order bias of the scheme.
5. Every control of section 5, and an altered formula that the program must reject.

A finite computation supports the statements; the proofs establish them.

## 7. Verification plan

Lean 4.37.0, Mathlib `b19a33db`; axiom audit; `leanchecker`; admitted challenge file, statement comparison, a wrong challenge; exports replayed directly by OxiLean and Nanoda (003 configuration), one parsed export per process. RLT SDK registration and RLT-RV requirement files are prepared; their replay is **deferred by agreement** and reported NOT_RUN. Outcomes PASS, FAIL, TIMEOUT, KILLED, NOT_RUN stay apart. Stop at Dan Hawkley's independent VPS acceptance.

## Changes after registration

None at registration.

No target, premise, classification rule or control was removed or weakened.

1. **Statements per row.** The 22 rows are 28 Lean statements: some rows are stated for a general noise and again for the filter. `error_variance` and `tendsto_error_variance` need only λ + G ≠ 0 or > 0, so they also cover −λ < G < 0.
2. **NC-D04** is stated for every initial law and every a ≤ 0 (`no_stationary`, in `Law.lean`), with the bound D·t on the variance from the noise (`le_noiseVar`).
3. **NC-D02, NC-D03** are stated as "f is the stationary variance of every admissible filter" (`IsStationaryVariance`), which the printed formula satisfies and the altered ones fail.
4. **Independent program.** For NC-D07 and NC-D08 it checks the arithmetic of the argument, which is all a finite computation can do there. It adds three partial correlations for KD-N1.
5. **Exports** have about 450 MB, twice those of 003. Statement correspondence rests on OxiLean's comparison. RLT's own statement digests are NOT_RUN: its reader needed 6 GB for 240 MB in 003.
6. **RLT-RV files.** The SDK registration, requirements and claims are prepared. The runners are left to the integration stage, where they can be tested.
7. **First engine trial: one step failed.** OxiLean found 27 of 28 statements and 52,825 of 52,828 supporting records identical to the challenge file. The differences were names only: an anonymous binder in `tendsto_law`, whose hidden name contains the module name, and the generated lemma for the numeral 2 inside `errorNoise`, named after the first definition of its file that uses it. The binder is now named, and `errorNoise` stands beside `ouVar`. Log: `evidence/failed-runs/engine-trial-1.log`.
8. **First clean-clone run: `leanchecker` was killed.** With all six modules in one process it reached about 5.7 GB on an 8 GB machine and gave no verdict. It now runs one module per process, near 2.8 GB each. Log: `evidence/failed-runs/clean-run-1.log`.

# RLT-KF-001D model correspondence: what is assumed, and where it comes from

Registered with [`REGISTRATION.md`](REGISTRATION.md), before any proof. PDF pages of v1.1.

## 1. White noise as Brownian increments

| Printed | Reading |
|---|---|
| "white noise of intensity κ" | the formal derivative of √κ·W with W a standard Brownian motion: over an interval of length h the noise contributes a centred Gaussian variable of variance κh, independent over disjoint intervals |
| ẋ = −(λ+G)x + Gξ_s + ξ_sim | the integral equation x(t) = x(0) − (λ+G)∫₀ᵗx(u) du + G(1/√Π)W_s(t) + √(2Σ)W_sim(t) for all t ≥ 0 |
| the observation y = s + ξ_s | the **integrated observation** Z(t) = ∫₀ᵗ s(u) du + (1/√Π)W_s(t), John Holder's confirmed convention (003 author reading, item 7) |

White noise has no value at a time. No statement of this stage evaluates ξ_s(t), y(t) or ẋ(t). The text itself supports the reading: it writes the uncorrected case as dx = −λx dt + √(2Σ) dW and calls Σ "half the diffusion intensity".

## 2. The hidden state and the filter

For t ≥ 0, almost surely, with s and ŝ continuous:

- hidden state: s(t) = s₀ − λ∫₀ᵗs du + √(2Σ)W_p(t)
- observation: Z(t) = ∫₀ᵗs du + (1/√Π)W_s(t)
- constant-gain filter: ŝ(t) = ŝ₀ − λ∫₀ᵗŝ du + G(Z(t) − ∫₀ᵗŝ du)
- error: x = ŝ − s

The page prints the error equation and names the filter in one sentence; the three equations above are **the reading taken here** of "a constant-gain filter for a hidden Ornstein–Uhlenbeck state".

**Sign.** For x = ŝ − s the process noise enters as −√(2Σ)W_p; for x = s − ŝ the sensory noise enters as −G(1/√Π)W_s. The print has both signs positive. Since −W is a Brownian motion, independent of whatever W is independent of, the printed equation holds with W_sim = −W_p. This is an equality of equations after renaming a noise, proved as KD-E2.

## 3. Premises

| ID | Premise | Printed? | Used for |
|---|---|---|---|
| M1 | λ > 0, Σ > 0, Π > 0 | "Fix λ, Σ > 0", Π ∈ (0, ∞) at Theorem 5.1; implied in chapter 3 | the formula, F > 0 |
| M2 | G ≥ 0, constant in time for each Π | Theorem 5.1; "constant-gain" | with M1: a = λ + G > 0 |
| M3 | a = λ + G > 0 (stability) | unprinted at Proposition 3.1; follows from M1 and M2 | decay, existence and uniqueness of the stationary law. The formula needs only this, so −λ < G < 0 is covered where the row says a > 0 |
| M4 | W_p and W_s are standard Brownian motions on one probability space, with almost surely continuous paths | "white noise of intensity …" | everything |
| M5 | **W_p and W_s are independent** (as processes) | **unprinted** at Proposition 3.1: the page gives two intensities and no joint statement; the proof's D = G²/Π + 2Σ adds them, which uses zero cross-covariance | D. For second moments, zero cross-covariance is enough; the law uses independence |
| M6 | the initial pair (s₀, ŝ₀) is independent of (W_p, W_s) | **unprinted** | the law of x(t). For mean and variance: x₀ ∈ L², uncorrelated with the noise. s₀ and ŝ₀ may depend on each other |
| M7 | "stationary variance" is the variance of the initial law that the dynamics keep | "stationary" | KD-S1, S2 |

**Filtration.** None is a premise. The solution at t is an explicit function of x₀ and the noise on [0, t] (KD-W2), so it is adapted to the raw filtration those generate; the filter is an explicit function of ŝ₀ and Z on [0, t] (KD-W3). No completion or right-continuity is used.

**To be proved, never assumed:** the error equation, the solution formula, every moment of x(t), the covariance of the combined noise, the Gaussian law, existence and uniqueness of the stationary law, D/(2a), the printed formula, the limits, existence of the model.

## 4. Outside the model

That G⋆ is the Kalman–Bucy gain or that any gain is optimal; a gain that varies in time; coloured noise (§3.8); stationarity of joint laws at several times; that a sensor, filter or organism follows the equation.

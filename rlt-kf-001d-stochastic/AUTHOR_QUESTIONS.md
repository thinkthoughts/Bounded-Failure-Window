# RLT-KF-001D: questions for John Holder

Each question gives the reading taken. "Agree" accepts it as stated. PDF pages of v1.1 (printed page = PDF page − 10).

1. **The filter (p. 24).** "The error equation of a constant-gain filter for a hidden Ornstein–Uhlenbeck state" is read as: ds = −λs dt + √(2Σ) dW_p; dZ = s dt + Π^{−1/2} dW_s; dŝ = −λŝ dt + G(dZ − ŝ dt); x = ŝ − s. Agree?

2. **Sign of the process noise.** With x = ŝ − s the process noise enters with a minus, and with x = s − ŝ the sensory noise does. The print has both plus. Since −W is a Brownian motion too, the printed equation holds with W_sim = −W_p, and no variance changes. Would a half-sentence in v1.2 help the reader?

3. **Independence of the two noises.** Proposition 3.1 gives two intensities and no joint statement; its proof adds them. With correlation ρ the stationary variance is [G²/Π + 2Σ − 2ρG√(2Σ/Π)]/(2(λ + G)) for x = ŝ − s. With one common noise, λ = G = Π = 1 and Σ = 1/2, it is 0 where the formula gives 1/2. Reading: ξ_s and ξ_sim are independent. Agree, and may v1.2 say "independent"?

4. **Initial values.** Reading: (s(0), ŝ(0)) is independent of both noises; s(0) and ŝ(0) may depend on each other. Agree?

5. **"Stationary variance".** Reading: the variance of the one law that the error equation keeps for all t. That law is N(0, σ²); it exists and is unique without any assumption on moments, and every initial law converges to it. Stationarity here concerns the law at one time; joint laws at several times are outside. Is that enough for your use of the word?

6. **Parameters.** Reading: λ, Σ, Π > 0 and G ≥ 0, as in Theorem 5.1, G constant in time for each Π. The finite-time variance and its limit need only λ + G > 0. Agree?

7. **White noise.** Reading: intensity κ means that the noise integrated over an interval of length h has variance κh, as your line "dx = −λx dt + √(2Σ) dW" indicates. Agree?

8. **The limits.** Proved for any gain that meets the printed conditions; differentiability or monotonicity of G is unneeded, and λ > 0 is used in both. Anything to add?

9. **Status.** We propose to describe KF-R09 as "proved for the stated model", with the premises of `MODEL_CORRESPONDENCE.md` listed beside it, and to leave the sealed 001 matrices as they are until the RLT-RV reconciliation. Agree?

10. **Scope kept out.** Optimality of G⋆ among filters (the Kalman–Bucy statement in Proposition 3.5), gains varying in time, and coloured noise. Which of these does your planned treatment of Theorem 7.6 rely on?

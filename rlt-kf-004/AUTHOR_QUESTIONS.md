# RLT-KF-004: questions for John Holder

Each question gives the reading taken. "Agree" accepts it as stated. PDF pages of v1.1.

1. **Scope of S_θ (pp. 45–46).** You placed coloured noise outside for 001D. Theorem 7.6 itself is about arbitrary spectral densities, so here S_θ is general exactly as printed, and the relay stays white. Agree?

2. **Which densities.** Reading: S_θ ≥ 0, even, measurable, with ∫S_θ/(1 + ω²)dω < ∞. This holds every constant and every integrable density. "White plus an ordinary coloured part" alone is too small for the proof: for S_θ₁ = 1 and S_θ₂ = ½·1_{[−1,1]} the added noise has density 1 − ½·1_{[−1,1]}, which is no such sum. Would you add a line on the class in v1.2?

3. **Observation.** Reading, as in 003 and 001D: the integrated observation over intervals, Y(a, b) = ∫ₐᵇs du + N(a, b). Agree?

4. **Causal past on the whole line.** Reading: Y(u ≤ t) means all increments over intervals that end by t. An integral anchored at 0 would, for t < 0, reveal the stretch from t to 0. Agree, and worth a half-sentence?

5. **Room for U (Definition 7.1).** "There are a random element U, independent of (s, Y_θ₂)": reading: on some probability space that carries (s, Y_θ₂) with its law. The original space may be too small for U. Agree?

6. **Signal.** Reading: S_s any integrable even density, positive almost everywhere, s Gaussian with continuous paths; the Ornstein–Uhlenbeck signal is an instance. Agree?

7. **(iv) ⇒ (ii).** The print localises at Lebesgue points with g(u) = ψ(u/L)cos(ω₀u). The Lean proof uses the targets Σcᵢs(tᵢ) and density of trigonometric polynomials in L²(S_s dω). It needs neither Lebesgue points nor the limit L → ∞, and it reaches the same conclusion. Your formula for Z = ∫g s is proved as printed. Would you like to mention the shorter route?

8. **Measurability of Z.** Z = ∫g(u)s(u)du is a measurable function of the path s once paths are continuous. Is a half-sentence welcome?

9. **Lévy paragraph.** It is proved as printed, as the alternative (i) ⇒ (ii) that you want to keep. Convergence of the mean-square errors follows from almost sure convergence of the conditional means and Fatou's lemma. Agree?

10. **Where S_s > 0 is used.** Only in (iv) ⇒ (ii). The arrows (ii) ⇒ (iii) ⇒ (i) ⇒ (iv) hold for every S_s. Worth saying?

11. **Status.** We propose "Theorem 7.6: proved for the stated model", with this register as the record. Agree?

12. **Next.** Corollaries 7.3 and 7.4, Proposition 7.5(2), and the sharpness results 7.8 and 7.9 now rest on proved ground. Which would you take first, or would you rather turn to the SDK and RLT-RV integration?

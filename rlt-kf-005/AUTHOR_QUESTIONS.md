# RLT-KF-005: questions for John Holder

Each question gives the reading taken. "Agree" accepts it as stated. PDF page 55 of v1.1.

1. **Which impulse responses.** Reading: h is a finite signed measure on ℝ, and h ∗ Y₂ is the mean-square integral ∫Y₂(I − u) dh(u). This holds δ, integrable kernels, delays and echoes. Agree, and would you name the class in v1.2?

2. **"h = δ" beyond that class.** For a filter given only by a transfer function H, the proof yields H = 1 almost everywhere, and hence h ∗ Y₂ = Y₂ almost surely. Changing H on a null set changes nothing. Reading: "h = δ" then means "the operator is the identity". Agree?

3. **The step H ≡ 1 ⇒ h = δ.** The spectral argument gives H = 1 almost everywhere. For finite measures H is continuous, so H = 1 everywhere, and uniqueness of the transform gives h = δ. Is a half-sentence welcome?

4. **Causality.** The proof uses it nowhere, and causality follows from the conclusion. The proposition therefore holds with "h linear and time-invariant", even with "h linear". Would you keep "causal" for the context of Definition 7.1, or drop it?

5. **"n independent" of what.** Reading: independent of the pair (s, y_θ₂), as in Definition 7.1. Two separate parts do the work: independence of s gives H = 1, and independence of y_θ₂ gives S_n. Independence of s alone fails: h = δ, n = −2η_θ₂ realises θ₂ itself, with S_n = 4S_θ₂. Agree, and worth saying in print?

6. **What n is.** The printed S_n presumes that n is stationary with a spectral density. That is a conclusion: independence and the joint laws force n to be stationary Gaussian noise of density S_θ₁ − S_θ₂. Would you like it stated?

7. **S_s > 0.** Reading: almost everywhere, as in Theorem 7.6. The argument is local: H = 1 at almost every frequency with S_s > 0, for any signal. Outside the signal band H is free (control NC-I02). Agree?

8. **A weaker condition for causal h (a remark, classical, outside the Lean proof).** The transfer function of a causal finite measure is the boundary value of a bounded analytic function. If H = 1 on a set of positive measure, then H = 1 throughout. So for causal h, S_s > 0 on a set of positive measure should already give h = δ. This is the one place where causality would earn its keep. Is it of interest for v1.2?

9. **"Realises θ₁".** Reading: equality of the joint process laws of (s, Y′) and (s, y_θ₁). The law of Y′ alone is too little: h = −δ, n = 0. Agree?

10. **An equivalence.** Parts 1 and 2 together give, for S_s > 0: a garbling by convolution plus independent noise exists exactly when S_θ₁ ≥ S_θ₂ almost everywhere. Would you print it?

11. **Status.** We propose "Proposition 7.5(2): proved for impulse responses that are finite signed measures; for general linear filters the filter is the identity", with this register as the record. Agree?

12. **Next.** By your order: Corollary 7.3, then the joint decision on SDK integration. For Corollary 7.3, is there any reading of the operator class that you want fixed beforehand, given questions 1 and 2?

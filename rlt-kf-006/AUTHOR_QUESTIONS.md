# RLT-KF-006: questions for John Holder

Each question gives the reading taken. "Agree" accepts it as stated. PDF page 55 of v1.1 unless stated. The first three answer your three points of 29 December.

1. **C2′ (printed H2′) can go.** The corollary is proved without it, and a causally ordered sweep with continuous P and infinitely many plateaus shows that it is a real restriction. The sentence "Plateaus are allowed by Theorem 2.4" can go too: monotonicity covers plateaus. Agree?

2. **Continuity does less than printed.** The classes Empty, All, lower ray, and the exclusion of windows, two rays and mixed classes follow from the order alone. Continuity decides only the right end: (θ₋, x) in place of (θ₋, x]. For a non-increasing P the exact condition is continuity from the right. Would you reorder the statement: classes first, then "if P is continuous, the right end is open"?

3. **Endpoints.** Proposed wording for any interval D: "the failure set is empty, D, or D ∩ (−∞, x) with x ∈ D and P(x) = R²". It gives [θ₋, x) when D has its left end, and D without its last point when D has its right end and x is that point. H1 can stay for Chapter 2. Would you print this form, or keep H1 and add a remark?

4. **Equality.** 𝓕 is defined with ">", so a plateau at height R² lies outside. With "≥" the right end would be closed. The rule at the ends becomes: All iff R² < inf P, or R² = inf P and the infimum is unattained. This replaces the approach directions of Theorem 2.2(2) here. Agree?

5. **Which metric.** Proposed wording: "For cyclostationary sweeps the corollary holds for P(θ, t) at each fixed t, for the worst phase, and for the average over the period, which may vary with θ." Added assumptions: for the average, a signal continuous in mean square with bounded variance. Agree?

6. **Fixed t against fixed phase.** "Pointwise in t" (Theorem 7.2) is about one common time. When the period itself is the sweep parameter, the error at a fixed fraction of the period can move against the order: in control NC-J08, θ₁ ⪯c θ₂ and half way through its own period θ₁ has error 0, θ₂ has ¼. "Posterior error at sample times" along Δt is such a reading unless grids are aligned, or unless it is read as the best phase. Would you add a sentence at Theorem 7.2 or in §7.5?

7. **Posterior and prior errors in §7.5.** Reading: posterior = infimum over t, prior = supremum over t, as in §6.3. Then all three metrics of §6.3 are non-increasing along a causal order, which is what the proof of Proposition 7.16 uses. For the infimum, openness of the failure set needs its own argument (NC-J10). Agree?

8. **Sharpness.** Every non-increasing curve between 0 and Var s is the error of some causally ordered sweep of the same signal. The construction shows the signal with a probability that depends on θ, so it is jointly stationary, non-Gaussian and nonlinear. Is a remark welcome that monotonicity is all the order gives?

9. **Counterexample 7.12.** Reading: Definition 7.1 for whole paths leaves P free. The formal control uses bits with a random unit delay, so that its error is exact; your latency formula is used as printed for the window at θ = 1. Agree that both belong to the record?

10. **"On the whole domain".** The latency sweep is ordered on each side of θ = 1 and has a window there. Worth citing at this phrase?

11. **Precision sweep in the proof of Corollary 7.4.** The classes along it need no continuity and no S_s > 0. Noted for the next stage only; nothing on Corollary 7.4 is done here.

12. **Status.** We propose "Corollary 7.3: proved for every sweep ordered by Definition 7.1, without C2′; for continuous P the failure set is empty, D, or D ∩ (−∞, x)", with this register as the record. Agree?

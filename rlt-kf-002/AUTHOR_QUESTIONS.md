# RLT-KF-002: questions for John Holder

Each question names the passage, the reading taken, and what was proved under it. "Agree" accepts the reading as stated. Answers will be recorded as an author reading, as for 001A/B and 001C, not as a machine check. Every proved statement is about the printed formulas.

1. **Hypotheses of Proposition 6.10 (section 6.2, lines 919–935).** Reading: λ > 0, Σ > 0, v > 0, τ > 0. The first two are your confirmed standing assumptions; v > 0 is not printed. It is needed: at v = 0 (C = 0) the equation has no positive root. Agree, and is a scope phrase such as "v > 0" wanted?

2. **"The positive root … that is P = 2C/(B + √(B² + 4AC))" (lines 927–935).** Proved: exactly one positive root, equal to the printed form, for every τ > 0. At τ = 1/λ the equation is linear (A = 0) and the printed form still holds, while the textbook form (−B + √(B² + 4AC))/(2A) does not. Agree that the τ = 1/λ case is intended to be covered?

3. **"Unimodal in τ, with its maximum at τ = 1/λ" (line 937).** Reading: strictly increasing on (0, 1/λ], strictly decreasing on [1/λ, ∞), and P(τ) = P_max only at τ = 1/λ. Agree?

4. **"Symmetric in log τ about τ = 1/λ" (line 938).** Reading: P(e^(−log λ + s)) = P(e^(−log λ − s)) for every real s, which is P(1/(λ²τ)) = P(τ). Agree?

5. **The two "~" relations (line 939).** Reading: the ratio of the two sides tends to 1, as τ → 0⁺ and as τ → ∞. The ordinary limits P → 0 are proved separately; they are weaker. Agree?

6. **Item 4 (lines 940–948).** Reading: the strict failure set of section 2.1, {τ > 0 : P(τ) > R²}, with R² > 0. Proved: it is exactly the open interval (τ₋, τ₊) for 0 < R² < P_max, with 0 < τ₋ < 1/λ < τ₊, and it is empty exactly when R² ≥ P_max. At R² = P_max the strict convention matters: with P ≥ R² the point τ = 1/λ would remain. Agree?

7. **Counterexample 6.11 (line 954).** Reading: the refuted sentence is "for all positive λ, Σ, v and R², the failure set along matched-variance τ is not a window". Proved false, and a window for every 0 < R² < P_max. The two comparisons in the sentence (precision, matched-zero-frequency τ) are cited, not part of this result. Agree with that scope?

8. **Premises.** Taken as premises: the intensities R_v = 2Σ + 2v/τ and 2Σ of the differenced observation; that the steady-state error covariance is the positive root of the printed Riccati equation; optimality over all estimators. Proved: the step from the printed Riccati equation to the quadratic. Is that the split you intend?

9. **A derived remark, for your consideration.** P_max = Fv/(F + v) with F = Σ/λ, so P_max < F and P_max < v (proved). Two consequences: the optimal window exists only for tolerances below the floor, so no failure along this sweep is an *excess* over F; and P_max is the error of estimating s from the single value y(t), since at τ = 1/λ signal and noise have proportional covariances and the past adds nothing (this second sentence is an explanation, checked numerically, not proved here). Would either be useful in section 6.2 or beside Counterexample 6.11?

10. **T10.6, zero-limit bound (`PREREG_t10.md` lines 167 and 222, `t10_tau_diag.py`).** The note says P/P_max ≥ 4·10⁻⁶ at λτ = 10^∓12 for all parameters. The asymptote is at least 4·10⁻⁶, but P lies slightly below it: at λ = Σ = v = 1 the exact value is 3.999992·10⁻⁶, which agrees with the 3.99999·10⁻⁶ that your run recorded. The attribution (criterion, not mathematics) stands; only "≥ 4·10⁻⁶" should read "≈" or "asymptotically". Agree?

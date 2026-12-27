-- FS03: Proposition 7.5(2) with `n` independent of the signal alone, which is FALSE (NC-I04), with the registered proof.
-- Where independence of the pair `(s, Y₂)` is required, independence of `s` is offered.
import RltKf005.Impulse
open RLT.KF004 RLT.KF005 MeasureTheory ProbabilityTheory
theorem fs03 {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : Measure Ω} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {s₁ : ℝ → Ω₁ → ℝ} {s₂ : ℝ → Ω₂ → ℝ} {N₁ : Span → Ω₁ → ℝ} {N₂ : Span → Ω₂ → ℝ} {Ss S₁ S₂ D : ℝ → ℝ} {x : ℝ → Ω → ℝ} {Y₂ Z n : Span → Ω → ℝ}
    (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hpos : ∀ᵐ ω, 0 < Ss ω) (hP : IsProbabilityMeasure P)
    (mx : ∀ t, Measurable (x t)) (mY : ∀ I, Measurable (Y₂ I)) (mZ : ∀ I, Measurable (Z I)) (mn : ∀ I, Measurable (n I))
    (hsignal : IndepFun (RLT.KF003.path n) (RLT.KF003.path x) P) (l₂ : jointLaw P x Y₂ = jointLaw μ₂ s₂ (obs s₂ N₂))
    (l₁ : jointLaw P x (fun I ω => Z I ω + n I ω) = jointLaw μ₁ s₁ (obs s₁ N₁)) {h : SignedMeasure ℝ} (hc : IsConv P Y₂ h Z)
    (hn : IsNoise P n D) : h = impulse ∧ (∀ᵐ ω, D ω = S₁ ω - S₂ ω) ∧ ∀ᵐ ω, 0 ≤ S₁ ω - S₂ ω :=
  proposition_7_5_2 h₁ h₂ hpos ⟨hP, mx, mY, mZ, mn, hsignal, l₂, l₁⟩ hc hn

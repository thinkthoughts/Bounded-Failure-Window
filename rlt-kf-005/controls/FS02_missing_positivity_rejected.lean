-- FS02: KI-H2 without `S_s > 0` almost everywhere, which is FALSE (NC-I01, NC-I02), with the registered proof.
-- Where positivity is required, the nonnegativity that every density has is offered.
import RltKf005.Impulse
open RLT.KF004 RLT.KF005 MeasureTheory
theorem fs02 {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : Measure Ω} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {s₁ : ℝ → Ω₁ → ℝ} {s₂ : ℝ → Ω₂ → ℝ} {N₁ : Span → Ω₁ → ℝ} {N₂ : Span → Ω₂ → ℝ} {Ss S₁ S₂ : ℝ → ℝ} {x : ℝ → Ω → ℝ} {Y₂ Z n : Span → Ω → ℝ}
    (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂) (hnonneg : ∀ᵐ ω, 0 ≤ Ss ω)
    (R : Realises P x Y₂ Z n (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) {H : ℝ → ℂ}
    (hH : IsFilter P Y₂ (fun ω => Ss ω + S₂ ω) H Z) : ∀ᵐ ω, H ω = 1 :=
  transfer_eq_one h₁ h₂ hnonneg R hH

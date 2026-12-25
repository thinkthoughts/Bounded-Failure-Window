-- FS02: Theorem 7.6 without `S_s > 0` almost everywhere, which is FALSE (NC-E01), with the registered proof.
-- Where positivity is required, the nonnegativity that every density has is offered.
import RltKf004.Orderings
open RLT.KF004 MeasureTheory
theorem fs02 {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {s₁ : ℝ → Ω₁ → ℝ} {s₂ : ℝ → Ω₂ → ℝ}
    {N₁ : Span → Ω₁ → ℝ} {N₂ : Span → Ω₂ → ℝ} {Ss S₁ S₂ : ℝ → ℝ} (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂)
    (hnonneg : ∀ᵐ ω, 0 ≤ Ss ω) (h : PathLE (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂))) : ∀ᵐ ω, S₂ ω ≤ S₁ ω :=
  dominates_of_path h₁ h₂ hnonneg h

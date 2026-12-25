-- FS03: arrow (ii) ⇒ (iii) with the spectral inequality reversed, which is FALSE (pcE_strict), with the registered proof.
import RltKf004.Orderings
open RLT.KF004 MeasureTheory
theorem fs03 {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {s₁ : ℝ → Ω₁ → ℝ} {s₂ : ℝ → Ω₂ → ℝ}
    {N₁ : Span → Ω₁ → ℝ} {N₂ : Span → Ω₂ → ℝ} {Ss S₁ S₂ : ℝ → ℝ} (h₁ : Model μ₁ s₁ N₁ Ss S₁) (h₂ : Model μ₂ s₂ N₂ Ss S₂)
    (hrev : ∀ᵐ ω, S₁ ω ≤ S₂ ω) : AdditiveLE (jointLaw μ₁ s₁ (obs s₁ N₁)) (jointLaw μ₂ s₂ (obs s₂ N₂)) :=
  ⟨_, additive_of_dominates h₁ h₂ hrev⟩

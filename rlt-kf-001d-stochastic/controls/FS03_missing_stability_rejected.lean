-- FS03: uniqueness of the stationary law with `a ≠ 0` in place of `0 < a`. The registered proof needs stability.
import RltKf001D.Law
open RLT.KF001D MeasureTheory ProbabilityTheory
open scoped NNReal
theorem fs03 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {D a : ℝ} {M : ℝ≥0 → Ω → ℝ} {x₀ : Ω → ℝ}
    {x : ℝ≥0 → Ω → ℝ} (h : Driving D M P) (hG : IsGaussianProcess M P) (ha : a ≠ 0) (hD : 0 ≤ D) (h0 : AEMeasurable x₀ P)
    (hi : IndepFun x₀ (fun ω t => M t ω) P) (hx : ∀ᵐ ω ∂P, IsSol a (x₀ ω) (fun u => M u ω) (fun u => x u ω))
    (hs : ∀ t, P.map (x t) = P.map x₀) : P.map x₀ = gaussianReal 0 (D / (2 * a)).toNNReal :=
  stationary_unique h hG ha hD h0 hi hx hs

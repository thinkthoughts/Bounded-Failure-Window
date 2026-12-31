-- FS03: Corollary 7.3 for garblings of whole paths, which is FALSE (NC-J05), with the registered proof.
-- Where causal garblings are required, garblings of whole paths are offered.
import RltKf006.Controls
open RLT.KF006 MeasureTheory Set
theorem fs03 {S J : Type} [MeasurableSpace S] [Preorder J] {A : Set J} {z : S → ℝ} {O : ℝ → Type} [∀ θ, MeasurableSpace (O θ)] {D : Set ℝ}
    {L : ∀ θ, Measure (S × (J → O θ))} (hpaths : ∀ θ₁ ∈ D, ∀ θ₂ ∈ D, θ₁ < θ₂ → WholePathLE (L θ₁) (L θ₂)) (hA : IsLowerSet A) (hz : Measurable z)
    (hZ : ∀ θ ∈ D, MemLp (fun p : S × (J → O θ) => z p.1) 2 (L θ)) : AntitoneOn (fun θ => err (L θ) A z) D :=
  (corollary_7_3 hpaths hA hz hZ).1

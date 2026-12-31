-- FS01: a TRUE statement (KJ-S1) with a script that cannot prove it. Lean must reject the script.
-- The rejection says nothing about the statement, which is proved in Shape.lean.
import RltKf006.Shape
open RLT.KF006
theorem fs01 {D : Set ℝ} {P : ℝ → ℝ} (hP : AntitoneOn P D) (R : ℝ) {θ η : ℝ} (hθ : θ ∈ failureSet D P R) (hη : η ∈ D) (h : η ≤ θ) :
    η ∈ failureSet D P R := by
  have h0 := hP

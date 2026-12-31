-- FS02: KJ-S3 without continuity, which is FALSE (NC-J02), with the registered proof. Where continuity is required, a bound is offered.
import RltKf006.Shape
open RLT.KF006 Set
theorem fs02 {D : Set ℝ} {P : ℝ → ℝ} (hD : D.OrdConnected) (hP : AntitoneOn P D) (hbounded : BddAbove (P '' D)) (R : ℝ) :
    failureSet D P R = ∅ ∨ failureSet D P R = D ∨
      ∃ x ∈ D, failureSet D P R = D ∩ Iio x ∧ P x = R ∧ IsLeast (D \ failureSet D P R) x ∧ (D ∩ Iio x).Nonempty :=
  trichotomy_lower hD hP hbounded R

-- FS01: a TRUE statement (KI-M2, one direction) with a script that cannot prove it. Lean must reject the script.
-- The rejection says nothing about the statement, which is proved in Impulse.lean.
import RltKf005.Impulse
open RLT.KF005 MeasureTheory
theorem fs01 (h : SignedMeasure ℝ) (hH : ∀ᵐ ω, transferOf h ω = 1) : h = impulse := by
  have h0 := hH

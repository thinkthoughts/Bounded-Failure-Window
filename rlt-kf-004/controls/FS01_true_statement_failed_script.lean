-- FS01: a TRUE statement (KE-S3, the monotone map) with a script that cannot prove it. Lean must reject the script.
-- The rejection says nothing about the statement, which is proved in Spectral.lean.
import RltKf004.Spectral
theorem fs01 {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxy : x < y) : a * x / (a + x) < a * y / (a + y) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  norm_num

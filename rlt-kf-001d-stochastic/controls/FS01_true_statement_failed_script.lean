-- FS01: a TRUE statement (KD-F1) with a script that cannot prove it. Lean must reject the script.
-- The rejection says nothing about the statement, which is proved in Relay.lean.
import RltKf001D.Relay
open RLT
theorem fs01 (lam Sig Pi G : ℝ) : (G ^ 2 / Pi + 2 * Sig) / (2 * (lam + G)) = KF001.variance lam Sig Pi G := by
  unfold KF001.variance
  norm_num

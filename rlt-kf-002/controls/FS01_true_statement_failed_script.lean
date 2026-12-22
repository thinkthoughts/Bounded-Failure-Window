-- FS-T01: a TRUE statement (KT-P1, the maximum value) with a script that cannot prove it.
-- Lean must reject the script. The rejection says nothing about the statement, which is proved in MatchedVariance.lean.
import RltKf002.MatchedVariance
open RLT.KF002
theorem fs01 {lam Sig v : ℝ} (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) :
    errP lam Sig v (1 / lam) = peakP lam Sig v := by
  unfold errP rootP peakP
  ring

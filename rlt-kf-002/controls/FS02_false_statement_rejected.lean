-- FS-T02: a FALSE statement (NC-T17, maximum value Σv/(Σ + v)), with the proof of the true one offered for it.
import RltKf002.MatchedVariance
open RLT.KF002
theorem fs02 {lam Sig v : ℝ} (hl : 0 < lam) (hS : 0 < Sig) (hv : 0 < v) :
    errP lam Sig v (1 / lam) = Sig * v / (Sig + v) := errP_inv hl hS hv

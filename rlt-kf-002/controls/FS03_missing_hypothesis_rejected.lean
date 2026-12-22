-- FS-T03: uniqueness of the root without p > 0, which is FALSE (NC-T06). The registered proof cannot be applied without it.
import RltKf002.MatchedVariance
open RLT.KF002
theorem fs03 {A B C p : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) :
    A * p ^ 2 + B * p - C = 0 ↔ p = rootP A B C := posRoot_iff hA hB hC (by positivity)

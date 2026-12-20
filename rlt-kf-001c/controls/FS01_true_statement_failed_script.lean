-- FS-C01: a TRUE statement (KF-CE1, the envelope identity) with a script that cannot prove it.
-- Lean must reject the script. The rejection says nothing about the statement, which is proved in Envelope.lean.
import RltKf001C.Envelope
open RLT.KF001 RLT.KF001C
theorem fs01 {n : ℝ} (hn : 0 ≤ n) : V n (qStar n) = qStar n := by
  unfold V qStar
  ring

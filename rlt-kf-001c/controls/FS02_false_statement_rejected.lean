-- FS-C02: a FALSE statement (NC-C08, envelope 1 − q⋆), with the proof of the true one offered for it.
import RltKf001C.Envelope
open RLT.KF001 RLT.KF001C
theorem fs02 {n : ℝ} (hn : 0 ≤ n) : V n (qStar n) = 1 - qStar n := V_qStar hn

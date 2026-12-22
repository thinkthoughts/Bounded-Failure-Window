"""Shared names for RLT-KF-002. TARGETS are the registered statements (REGISTRATION.md section 4), in order;
lean/ChallengeT.lean states exactly these, admitted."""
PREFIX = "RLT.KF002."
ROWS = {
    "KT-Q1": ["riccati_iff_quadratic"],
    "KT-R1": ["rootP_pos", "rootP_quadratic", "posRoot_iff", "existsUnique_posRoot"],
    "KT-R2": ["errP_pos", "errP_quadratic", "errP_iff", "existsUnique_errP"],
    "KT-R3": ["rootP_zero", "coefA_eq_zero_iff", "rootP_eq_textbook"],
    "KT-M1": ["rootP_strictAntiOn"],
    "KT-U1": ["coefA_strictAntiOn", "coefA_strictMonoOn"],
    "KT-U2": ["errP_strictMonoOn", "errP_strictAntiOn"],
    "KT-U3": ["errP_le_peakP", "errP_eq_peakP_iff"],
    "KT-P1": ["errP_inv"],
    "KT-P2": ["peakP_eq_floor_form", "peakP_lt_floor", "peakP_lt_noise"],
    "KT-S1": ["coefA_reciprocal", "errP_reciprocal"], "KT-S2": ["errP_log_symm"], "KT-S3": ["errP_eq_errP_iff"],
    "KT-A1": ["tendsto_ratio_zero", "tendsto_ratio_atTop"], "KT-A2": ["isEquivalent_zero", "isEquivalent_atTop"],
    "KT-A3": ["tendsto_errP_zero", "tendsto_errP_atTop"],
    "KT-W1": ["thrA_pos_iff"], "KT-W2": ["tau_order"], "KT-W3": ["tau_mul"],
    "KT-W4": ["tau_quadratic_iff", "errP_boundary"], "KT-W5": ["failureSet_eq_Ioo"],
    "KT-E1": ["failureSet_eq_empty", "failureSet_eq_empty_iff"],
    "KT-X1": ["failureSet_isWindow", "not_never_window"], "KT-X2": ["failureSet_example"],
    "KT-X3": ["failureSet_isWindow_iff"], "KT-X4": ["failureSet_floor_empty"],
}
TARGETS = [PREFIX + n for names in ROWS.values() for n in names]
DEFINITIONS = [PREFIX + n for n in ("coefA", "coefB", "coefC", "rootP", "errP", "peakP", "thrA", "tauMinus", "tauPlus",
                                    "failureSet", "IsWindow")]
CONTROLS = [PREFIX + "Controls." + n for n in (
    "ncT01_coefB", "ncT02_coefC", "ncT03_discriminant", "ncT04_conjugate_root", "ncT05_textbook_degenerate",
    "ncT06_unique_without_sign", "ncT07_A_negative", "ncT08_C_zero", "ncT09_lambda_negative", "ncT10_tau_zero",
    "ncT11_coefA_without_square", "ncT12_coefA_without_tau", "ncT13_wrong_partner", "ncT14_linear_symmetry",
    "ncT15_direction", "ncT16_position", "ncT17_value", "ncT18_constant_zero", "ncT19_limit_is_not_ratio",
    "ncT20_constant_infinity", "ncT21_threshold_power", "ncT22_radicand", "ncT23_product", "ncT24_closed_window",
    "ncT25_weak_convention", "ncT26_window_below_floor", "ncT27_tolerance_zero")]
# Constants that occur in the registered statements. They are exported before the statements, in every export that is compared:
# the exporter writes one copy of terms that differ in binder names only, with the names it met first, and RLT's statement digest
# covers binder names. Without a common opening, proofs met earlier in the export change those names and with them the digest.
STATEMENT_CONSTANTS = """
    And Asymptotics.IsEquivalent DivInvMonoid.toDiv EmptyCollection.emptyCollection Eq ExistsUnique
    Filter.Tendsto Filter.atTop HAdd.hAdd HDiv.hDiv HMul.hMul HPow.hPow HSub.hSub Iff LE.le LT.lt Monoid.toNPow
    NPow.toPow Nat Nat.instAtLeastTwoHAddOfNat Nat.instNeZeroSucc Neg.neg Not OfNat.ofNat One.toOfNat1 Or
    PseudoMetricSpace.toUniformSpace Real Real.exp Real.instAdd Real.instDivInvMonoid Real.instLE Real.instLT
    Real.instMonoid Real.instMul Real.instNatCast Real.instNeg Real.instOne Real.instPreorder Real.instSub
    Real.instZero Real.log Real.normedAddCommGroup Real.pseudoMetricSpace Real.sqrt Set Set.Ici Set.Ioc Set.Ioi
    Set.Ioo Set.instEmptyCollection StrictAntiOn StrictMonoOn UniformSpace.toTopologicalSpace Zero.toOfNat0
    instHAdd instHDiv instHMul instHPow instHSub instOfNatAtLeastTwo instOfNatNat nhds nhdsWithin
""".split()
OPENING = DEFINITIONS + STATEMENT_CONSTANTS
WRONG = PREFIX + "errP_inv"
EXPORTS = {
    "solution.ndjson": ("RltKf002.MatchedVariance", OPENING + TARGETS),
    "challenge.ndjson": ("ChallengeT", OPENING + TARGETS),
    "challenge-wrong.ndjson": ("ChallengeTWrong", OPENING + [WRONG]),
    "controls.ndjson": ("RltKf002.NegativeControls", CONTROLS),
}
LEAN_TOOLCHAIN = "leanprover/lean4:v4.37.0"
THESIS_COMMIT = "99ff3d16c88d8a65b24cc32129a87c2230d97be3"
BASELINE_COMMIT = "4fb4059d841d407cb30bd7236c014f88cf1580a2"
REGISTRATION_COMMIT = "6b2210cfabcc42be201feaf9f0838a7d369e10f0"

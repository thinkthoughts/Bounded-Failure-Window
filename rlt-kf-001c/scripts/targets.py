"""Shared names for RLT-KF-001C. TARGETS are the registered statements (REGISTRATION.md section 4), in order;
lean/ChallengeC.lean states exactly these, admitted."""
PREFIX = "RLT.KF001C."
ROWS = {
    "KF-CD1": ["hasDerivAt_V_q"], "KF-CD1g": ["hasDerivAt_V_q_of_ne"],
    "KF-CD2": ["hasDerivAt_V_nu"], "KF-CD2g": ["hasDerivAt_V_nu_of_ne"],
    "KF-CD3": ["dVdq_task14", "dVdnu_task14"],
    "KF-CS1": ["dVdq_eq_zero_iff_quadratic"], "KF-CS2": ["quadratic_eq_zero_iff"], "KF-CS3": ["dVdq_eq_zero_iff"],
    "KF-CS4": ["qStar_eq_proof_form"], "KF-CS5": ["qStar_relation"], "KF-CS6": ["dVdq_neg_iff", "dVdq_pos_iff"],
    "KF-CS7": ["dVdnu_eq_zero_iff", "dVdnu_pos_iff", "dVdnu_neg_iff"], "KF-CS8": ["no_joint_stationary"],
    "KF-CE1": ["V_qStar"], "KF-CE2": ["V_qStar_step"],
    "KF-CE3": ["V_qStar_le", "V_qStar_lt", "V_isMinOn", "V_eq_min_iff"],
    "KF-CM1": ["V_strictAntiOn"], "KF-CM2": ["V_strictMonoOn"],
    "KF-CM3": ["V_nu_strictMonoOn", "V_nu_strictAntiOn", "V_nu_const"],
    "KF-CB1": ["qStar_pos", "qStar_lt_one", "two_mul_qStar_lt_two"], "KF-CB2": ["V_qStar_lt_one"],
    "KF-CB3": ["qStar_zero", "qStar_strictAntiOn", "tendsto_qStar_zero", "tendsto_qStar_atTop"],
    "KF-CB4": ["dVdq_zero", "tendsto_V_atTop"],
    "KF-CK1": ["sigStar_pos", "sigStar_riccati", "riccati_root_unique"], "KF-CK2": ["gStar_eq"],
    "KF-CK3": ["sigStar_div_floor", "q_gStar"], "KF-CK4": ["variance_gStar"],
    "KF-CK5": ["hasDerivAt_variance", "hasDerivAt_variance_of_ne"], "KF-CK6": ["dVardG_eq_zero_iff"],
    "KF-CK7": ["sigStar_le_variance", "variance_eq_sigStar_iff"], "KF-CK7x": ["sigStar_le_variance_of_den_pos"],
    "KF-CK8": ["variance_strictAntiOn", "variance_strictMonoOn"],
    "KF-CK9": ["sigStar_lt_floor", "gStar_lt", "sigStar_strictAntiOn", "tendsto_sigStar_zero"],
}
TARGETS = [PREFIX + n for names in ROWS.values() for n in names]
DEFINITIONS = ["RLT.KF001." + n for n in ("floorVar", "variance", "nu", "q", "V")] + \
    [PREFIX + n for n in ("dVdq", "dVdnu", "qStar", "sigStar", "gStar", "dVardG")]
CONTROLS = [PREFIX + "Controls." + n for n in (
    "ncC01_dq_factor_two", "ncC02_dq_constant_sign", "ncC03_dq_sign", "ncC04_dnu_sign",
    "ncC05_dnu_task14_without_four", "ncC06_root_without_one", "ncC07_root_half", "ncC08_envelope_one_minus",
    "ncC09_envelope_square", "ncC10_bound_half", "ncC11_direction", "ncC12_no_turning_point",
    "ncC13_nu_threshold_one", "ncC14_unique_root_without_sign", "ncC15_minimum_without_sign", "ncC16_nu_zero",
    "ncC17_nu_minus_one", "ncC18_sigma_zero", "ncC19_lambda_negative", "ncC20_riccati_wrong_root",
    "ncC21_zero_stationary", "ncC22_strict_everywhere")]
WRONG = PREFIX + "V_qStar"
EXPORTS = {
    "solution.ndjson": ("RltKf001C.Envelope", TARGETS),
    "challenge.ndjson": ("ChallengeC", TARGETS),
    "challenge-wrong.ndjson": ("ChallengeCWrong", [WRONG]),
    "controls.ndjson": ("RltKf001C.NegativeControls", CONTROLS),
}
LEAN_TOOLCHAIN = "leanprover/lean4:v4.37.0"
THESIS_COMMIT = "99ff3d16c88d8a65b24cc32129a87c2230d97be3"
BASELINE_COMMIT = "fe9c1f04d77353424c83ce28f28cf061ddfd6a3f"

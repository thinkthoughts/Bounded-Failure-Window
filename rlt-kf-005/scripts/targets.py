"""Shared names for RLT-KF-005. TARGETS are the registered statements (REGISTRATION.md section 4), in order;
lean/ChallengeI.lean states exactly these, admitted."""
PREFIX = "RLT.KF005."
ROWS = {
    "KI-X1": ["filter_cross_spectrum"], "KI-X2": ["realised_cross_spectrum"],
    "KI-H1": ["transfer_eq_one_on"], "KI-H2": ["transfer_eq_one"], "KI-I": ["linear_part_eq"],
    "KI-B": ["spectral_balance"], "KI-N1": ["noise_density"], "KI-N2": ["difference_nonneg"], "KI-N3": ["noise_law"],
    "KI-U": ["density_unique"], "KI-M1": ["IsConv.isFilter"], "KI-M2": ["transfer_one_iff_impulse"],
    "KI-P": ["proposition_7_5_2"], "KI-M3": ["isConv_impulse", "isConv_of_paths"],
    "KI-C": ["garbling_is_causal"], "KI-E": ["convolution_garbling_iff"],
}
TARGETS = [PREFIX + n for names in ROWS.values() for n in names]
DEFINITIONS = [PREFIX + n for n in (
    "spanFT", "shift", "Transfer", "filtSym", "IsFilter", "sint", "IsConv", "transferOf", "impulse", "Realises", "LinGarbling")]
CONTROLS = [PREFIX + n for n in (
    "ncI01_no_signal", "ncI02_band_gap", "ncI03_dependent_on_signal", "ncI04_dependent_on_observation", "ncI05_separate_laws",
    "ncI06_one_frequency", "ncI07_reversed", "pcI_strict")]
WRONG = PREFIX + "proposition_7_5_2"
# Constants that occur in the registered statements, and the statements themselves as definitions, open every compared export.
# lean/RltKf005/CarrierCmd.lean says why.
STATEMENT_CONSTANTS = """
    AddCommMonoidWithOne.toAddMonoidWithOne AddMonoidWithOne.toNatCast And Complex Complex.I Complex.exp
    Complex.instMul Complex.instNeg Complex.instNorm Complex.instOne Complex.ofReal Complex.re
    ContinuousENorm.toENorm ENNReal ENNReal.instAddCommMonoidWithOne ESeminormedAddMonoid.toContinuousENorm Eq
    Exists Filter.Eventually Filter.EventuallyEq Function.uncurry HAdd.hAdd HMul.hMul HPow.hPow HSub.hSub Iff
    InnerProductSpace.toNormedSpace LE.le LT.lt Max.max Measurable MeasurableSpace MeasurableSpace.pi
    MeasureTheory.IsProbabilityMeasure MeasureTheory.Measure MeasureTheory.Measure.instFunLike
    MeasureTheory.Measure.instOuterMeasureClass MeasureTheory.MeasureSpace.toMeasurableSpace
    MeasureTheory.MeasureSpace.volume MeasureTheory.MemLp MeasureTheory.SignedMeasure MeasureTheory.ae
    MeasureTheory.integral Monoid.toNPow NPow.toPow Nat Nat.instAtLeastTwoHAddOfNat Nat.instNeZeroSucc Neg.neg
    NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing NonUnitalSeminormedRing.toSeminormedAddCommGroup
    Norm.norm NormedAddCommGroup.toSeminormedAddCommGroup NormedCommRing.toSeminormedCommRing OfNat.ofNat
    One.toOfNat1 Prod Prod.instMeasurableSpace PseudoMetricSpace.toUniformSpace RCLike.toInnerProductSpaceReal
    RLT.KF003.CausalGarbling RLT.KF003.path RLT.KF004.Admissible RLT.KF004.IsNoise RLT.KF004.Model
    RLT.KF004.Span RLT.KF004.instPreorderSpan RLT.KF004.jointLaw RLT.KF004.obs RLT.KF004.spec Real Real.instAdd
    Real.instLE Real.instLT Real.instMax Real.instMonoid Real.instMul Real.instRCLike Real.instSub Real.instZero
    Real.measurableSpace Real.measureSpace Real.normedAddCommGroup Real.normedCommRing Real.pseudoMetricSpace
    SeminormedAddCommGroup.toSeminormedAddGroup SeminormedAddGroup.toESeminormedAddMonoid
    SeminormedAddGroup.toPseudoMetricSpace SeminormedCommRing.toNonUnitalSeminormedCommRing
    UniformSpace.toTopologicalSpace Zero.toOfNat0 instHAdd instHMul instHPow instHSub instOfNatAtLeastTwo
    instOfNatNat
""".split()
CARRIERS = [t.replace(PREFIX, PREFIX + "Carrier.", 1) for t in TARGETS]
OPENING = DEFINITIONS + STATEMENT_CONSTANTS
EXPORTS = {
    "solution.ndjson": ("RltKf005.Carriers", OPENING + CARRIERS + TARGETS),
    "challenge.ndjson": ("ChallengeICarriers", OPENING + CARRIERS + TARGETS),
    "challenge-wrong.ndjson": ("ChallengeIWrong", OPENING + [WRONG]),
    "controls.ndjson": ("RltKf005.Controls", CONTROLS),
}
LEAN_TOOLCHAIN = "leanprover/lean4:v4.37.0"
THESIS_COMMIT = "99ff3d16c88d8a65b24cc32129a87c2230d97be3"
BASELINE_COMMIT = "6275799081a47c16311564e3f70a25031fc807de"
REGISTRATION_COMMIT = "7debff1605e4dfbbe80bbfbff45cb682cdb8c057"

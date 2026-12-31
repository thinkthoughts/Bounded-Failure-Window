"""Shared names for RLT-KF-006. TARGETS are the registered statements (REGISTRATION.md section 4), in order;
lean/ChallengeJ.lean states exactly these, admitted."""
PREFIX = "RLT.KF006."
ROWS = {
    "KJ-S1": ["initial_segment"], "KJ-S2": ["class_of_antitone", "class_of_monotone"], "KJ-S3": ["trichotomy_lower", "trichotomy_upper"],
    "KJ-S4": ["open_iff_right_continuous"], "KJ-S5": ["thresholds"], "KJ-S6": ["limits_exist"], "KJ-S7": ["nonstrict_lower", "plateau_excluded"],
    "KJ-E1": ["endpoint_forms_lower"], "KJ-E2": ["endpoint_forms_upper"], "KJ-E3": ["every_form_occurs"], "KJ-E4": ["window_iff_component"],
    "KJ-O1": ["err_le_of_causalLE"], "KJ-O2": ["err_of_process"], "KJ-O3": ["corollary_7_3"], "KJ-O4": ["corollary_7_3_reverse"],
    "KJ-O5": ["precision_sweep"], "KJ-O6": ["realisation"],
    "KJ-C1": ["phaseErr_periodic", "phaseErr_const"], "KJ-C2": ["corollary_7_3_cyclostationary"], "KJ-C3": ["worst_phase"], "KJ-C4": ["best_phase"],
    "KJ-C5": ["window_average"], "KJ-C6": ["phaseErr_measurable"], "KJ-C7": ["average_le_of_periodic", "own_period_average"],
    "KJ-C8": ["average_continuous"],
}
TARGETS = [PREFIX + n for names in ROWS.values() for n in names]
DEFINITIONS = [PREFIX + n for n in (
    "failureSet", "LowerRay", "UpperRay", "HasWindow", "LowerClass", "UpperClass", "Forms", "FinitelyManyPieces", "CausalLE", "err", "phaseErr",
    "Cyclostationary", "average")]
CONTROLS = [PREFIX + n for n in (
    "ncJ01_infinitely_many_plateaus", "ncJ02_closed_end", "ncJ03_left_end", "ncJ04_strictness", "ncJ05_causality", "ncJ06_signal_independence",
    "ncJ07_separate_laws", "ncJ08_fixed_fraction", "ncJ09_average_order", "ncJ10_best_phase", "ncJ11_latency", "pcJ_strict")]
WRONG = PREFIX + "corollary_7_3"
# Constants that occur in the registered statements, and the statements themselves as definitions, open every compared export.
# lean/RltKf006/CarrierCmd.lean says why.
STATEMENT_CONSTANTS = """
    AddCommMonoidWithOne.toAddMonoidWithOne AddMonoidWithOne.toNatCast And Antitone AntitoneOn BddAbove BddBelow
    Bool Bool.instMeasurableSpace CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra
    CompleteBooleanAlgebra.toCompleteLattice CompleteLattice.toCompletePartialOrder
    CompletePartialOrder.toPartialOrder Continuous ContinuousENorm.toENorm ContinuousOn ContinuousWithinAt
    DistribLattice.toLattice DivInvMonoid.toDiv ENNReal ENNReal.instAddCommMonoidWithOne ENNReal.instOne
    ESeminormedAddMonoid.toContinuousENorm EmptyCollection.emptyCollection Eq Exists Filter.Eventually
    Filter.Tendsto Filter.atBot Filter.atTop Function.Periodic Function.comp GT.gt HAdd.hAdd HDiv.hDiv HMul.hMul
    HPow.hPow HSub.hSub Iff InfSet.sInf InnerProductSpace.toNormedSpace IntervalIntegrable IsGreatest IsLeast
    IsLowerSet IsOpen LE.le LT.lt Lattice.toSemilatticeInf LinearOrder Measurable MeasurableSpace
    MeasurableSpace.pi MeasureTheory.IsProbabilityMeasure MeasureTheory.Measure
    MeasureTheory.Measure.instFunLike MeasureTheory.Measure.instOuterMeasureClass MeasureTheory.Measure.map
    MeasureTheory.MeasureSpace.toMeasurableSpace MeasureTheory.MeasureSpace.volume MeasureTheory.MemLp
    MeasureTheory.ae MeasureTheory.integral Membership.mem Min.min Monoid.toNPow Monotone MonotoneOn NPow.toPow
    Nat Nat.instAtLeastTwoHAddOfNat Nat.instNeZeroSucc Ne NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing
    NonUnitalSeminormedRing.toSeminormedAddCommGroup NormedAddCommGroup.toNormedAddGroup
    NormedAddCommGroup.toSeminormedAddCommGroup NormedAddGroup.toENormedAddMonoid
    NormedCommRing.toSeminormedCommRing Not OfNat.ofNat One.toOfNat1 Or PartialOrder.toPreorder Preorder
    Preorder.toLE Preorder.toLT Prod Prod.fst Prod.instMeasurableSpace Prod.mk PseudoMetricSpace.toUniformSpace
    RCLike.toInnerProductSpaceReal RLT.KF003.mse RLT.KF003.obsField RLT.KF003.path RLT.KF004.Model
    RLT.KF004.Span RLT.KF004.Span.mk RLT.KF004.instPreorderSpan RLT.KF004.jointLaw RLT.KF004.obs Real
    Real.instAdd Real.instAddGroup Real.instDivInvMonoid Real.instInfSet Real.instLE Real.instLT Real.instMonoid
    Real.instMul Real.instNatCast Real.instOne Real.instPreorder Real.instRCLike Real.instSub Real.instSupSet
    Real.instZero Real.lattice Real.linearOrder Real.measurableSpace Real.measureSpace Real.normedAddCommGroup
    Real.normedCommRing Real.pseudoMetricSpace SDiff.sdiff SemilatticeInf.toPartialOrder
    SeminormedAddCommGroup.toSeminormedAddGroup SeminormedAddGroup.toESeminormedAddMonoid
    SeminormedAddGroup.toPseudoMetricSpace SeminormedCommRing.toNonUnitalSeminormedCommRing Set Set.Icc Set.Ici
    Set.Ico Set.Iic Set.Iio Set.Ioc Set.Ioi Set.Ioo Set.Nonempty Set.OrdConnected Set.iUnion Set.image
    Set.instCompleteAtomicBooleanAlgebra Set.instEmptyCollection Set.instLE Set.instMembership Set.instMin
    Set.instSDiff Set.ofPred Set.ordConnectedComponent Set.range Set.univ SupSet.sSup
    UniformSpace.toTopologicalSpace Zero.toOfNat0 abs iInf iSup instDistribLatticeOfLinearOrder instHAdd
    instHDiv instHMul instHPow instHSub instOfNatAtLeastTwo instOfNatNat intervalIntegral nhds nhdsWithin
""".split()
CARRIERS = [t.replace(PREFIX, PREFIX + "Carrier.", 1) for t in TARGETS]
OPENING = DEFINITIONS + STATEMENT_CONSTANTS
EXPORTS = {
    "solution.ndjson": ("RltKf006.Carriers", OPENING + CARRIERS + TARGETS),
    "challenge.ndjson": ("ChallengeJCarriers", OPENING + CARRIERS + TARGETS),
    "challenge-wrong.ndjson": ("ChallengeJWrong", OPENING + [WRONG]),
    "controls.ndjson": ("RltKf006.Controls", CONTROLS),
}
LEAN_TOOLCHAIN = "leanprover/lean4:v4.37.0"
THESIS_COMMIT = "99ff3d16c88d8a65b24cc32129a87c2230d97be3"
BASELINE_COMMIT = "c1abcf0cfab584c4824de8ab20643947c962e38e"
REGISTRATION_COMMIT = "e324f84fb62dd5253343b451973a08fb18d40cb6"

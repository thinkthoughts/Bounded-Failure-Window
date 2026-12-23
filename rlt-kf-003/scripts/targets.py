"""Shared names for RLT-KF-003. TARGETS are the registered statements (REGISTRATION.md section 6), in order;
lean/ChallengeG.lean states exactly these, admitted."""
PREFIX = "RLT.KF003."
ROWS = {
    "GL-P1": ["residual_orthogonal"], "GL-P2": ["mse_pythagoras"], "GL-P3": ["mse_le_of_measurable", "mse_eq_iff"],
    "GL-P4": ["condExp_eq_projection"], "GL-M1": ["mse_gap"], "GL-M2": ["mse_antitone"],
    "GL-I1": ["condExp_sup_of_indep"], "GL-I2": ["condExp_obs_noise"],
    "GL-C1": ["condIndep_of_indep"], "GL-C2": ["markov_mse_le"],
    "GL-L1": ["lemma76a_printed"], "GL-L2": ["lemma76a_core"], "GL-L3": ["mse_eq_of_law"], "GL-L4": ["lemma76a_transferred"],
    "GL-L5": ["lemma76a_ae"],
    "GL-T1": ["causal_mse_le"], "GL-T2": ["causal_transferred"], "GL-T3": ["CausalGarbling.toGarbling"],
    "GL-T4": ["causal_two_sided"], "GL-T5": ["obsField_univ"],
}
TARGETS = [PREFIX + n for names in ROWS.values() for n in names]
DEFINITIONS = [PREFIX + n for n in ("mse", "sig", "obsField", "path", "Garbling", "CausalGarbling")]
CONTROLS = [PREFIX + "Controls." + n for n in (
    "ncG01_pairwise_independence", "ncG02_pairwise_condExp", "ncG03_measurability", "ncG04_marginal_laws",
    "ncG05_single_time_laws", "ncG06_direction", "ncG07_strict", "ncG08_target", "ncG09_causality", "ncG10_estimator",
    "pcG1_strict_garbling")]
WRONG = PREFIX + "lemma76a_transferred"
# Constants that occur in the registered statements. As in 002, they open every compared export: the exporter keeps one copy of terms
# that differ in binder names only, with the names it met first, and RLT's statement digest covers binder names.
STATEMENT_CONSTANTS = """
    AddCommGroup.toAddCommMonoid AddCommGroup.toAddGroup AddCommMonoidWithOne.toAddMonoidWithOne
    AddMonoidWithOne.toNatCast AddSubgroup AddSubgroup.instSetLike CommSemiring.toSemiring
    CompleteLattice.toConditionallyCompleteLattice ConditionallyCompleteLattice.toLattice ContinuousENorm.toENorm
    ContinuousLinearMap ContinuousLinearMap.funLike DFunLike.coe DenselyNormedField.toNormedField ENNReal
    ENNReal.instAddCommMonoidWithOne ESeminormedAddMonoid.toContinuousENorm Eq Fact.mk Field.toSemifield
    Filter.EventuallyEq Function.comp GE.ge HAdd.hAdd HMul.hMul HPow.hPow HSub.hSub Iff
    InnerProductSpace.toNormedSpace LE.le Lattice.toSemilatticeSup Max.max Measurable Measurable.comap_le
    MeasurableSpace MeasurableSpace.instCompleteLattice MeasurableSpace.instLE MeasurableSpace.pi
    MeasureTheory.AEEqFun MeasureTheory.AEEqFun.cast MeasureTheory.AEEqFun.instAddGroup MeasureTheory.Integrable
    MeasureTheory.IsProbabilityMeasure MeasureTheory.IsZeroOrProbabilityMeasure.toIsFiniteMeasure
    MeasureTheory.L2.innerProductSpace MeasureTheory.Lp MeasureTheory.Lp._proof_4
    MeasureTheory.Lp.instNormedAddCommGroup MeasureTheory.Measure MeasureTheory.Measure.instFunLike
    MeasureTheory.Measure.instOuterMeasureClass MeasureTheory.Measure.map MeasureTheory.MemLp MeasureTheory.MemLp.toLp
    MeasureTheory.StronglyMeasurable MeasureTheory.ae MeasureTheory.condExp
    MeasureTheory.instCompleteSpaceSubtypeAEEqFunMemAddSubgroupLpSubmoduleLpMeasOfFactLeMeasurableSpace
    MeasureTheory.instIsZeroOrProbabilityMeasureOfIsProbabilityMeasure MeasureTheory.integral MeasureTheory.lpMeas
    Membership.mem Monoid.toNPow NPow.toPow Nat Nat.instAtLeastTwoHAddOfNat Nat.instNeZeroSucc
    NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing NonUnitalSeminormedRing.toSeminormedAddCommGroup
    NormedAddCommGroup.toAddCommGroup NormedAddCommGroup.toSeminormedAddCommGroup NormedCommRing.toSeminormedCommRing
    NormedField.toField NormedSpace.toModule OfNat.ofNat Preorder ProbabilityTheory.CondIndep ProbabilityTheory.Indep
    ProbabilityTheory.IndepFun Prod Prod.instMeasurableSpace Prod.mk PseudoMetricSpace.toUniformSpace
    RCLike.toDenselyNormedField RCLike.toInnerProductSpaceReal Real Real.instAdd Real.instCompleteSpace Real.instLE
    Real.instMonoid Real.instMul Real.instRCLike Real.instSub Real.instZero Real.measurableSpace
    Real.normedAddCommGroup Real.normedCommRing Real.pseudoMetricSpace RingHom.id Semifield.toCommSemiring
    SemilatticeSup.toMax SeminormedAddCommGroup.toIsTopologicalAddGroup SeminormedAddCommGroup.toPseudoMetricSpace
    SeminormedAddCommGroup.toSeminormedAddGroup SeminormedAddGroup.toESeminormedAddMonoid
    SeminormedAddGroup.toPseudoMetricSpace SeminormedCommRing.toNonUnitalSeminormedCommRing
    Semiring.toNonAssocSemiring Set.Iic Set.univ SetLike.instMembership StandardBorelSpace
    Submodule.HasOrthogonalProjection.ofCompleteSpace Submodule.starProjection Subtype Subtype.val
    UniformSpace.toTopologicalSpace Zero.toOfNat0 fact_one_le_two_ennreal instHAdd instHMul instHPow instHSub
    instOfNatAtLeastTwo instOfNatNat
""".split()
OPENING = DEFINITIONS + STATEMENT_CONSTANTS
# The statements themselves as definitions, exported before every proof (lean/RltKf003/CarrierCmd.lean says why).
CARRIERS = [t.replace(PREFIX, PREFIX + "Carrier.", 1) for t in TARGETS]
EXPORTS = {
    "solution.ndjson": ("RltKf003.Carriers", OPENING + CARRIERS + TARGETS),
    "challenge.ndjson": ("ChallengeGCarriers", OPENING + CARRIERS + TARGETS),
    "challenge-wrong.ndjson": ("ChallengeGWrong", OPENING + [WRONG]),
    "controls.ndjson": ("RltKf003.Controls", CONTROLS),
}
LEAN_TOOLCHAIN = "leanprover/lean4:v4.37.0"
THESIS_COMMIT = "99ff3d16c88d8a65b24cc32129a87c2230d97be3"
BASELINE_COMMIT = "fb53e7c0a341c19e9a718b2013a1443e26978c8a"
REGISTRATION_COMMIT = "ede5726a6968166d07fb11604837849684c44497"

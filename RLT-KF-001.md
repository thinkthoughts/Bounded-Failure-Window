# RLT-KF-001 — Normal Form

Status: proposed research; no independent proof or replay claimed. Starting point nominated by John Holder. Source: [Thesis chapter 3](https://github.com/thinkthoughts/Bounded-Failure-Window/blob/99ff3d16c88d8a65b24cc32129a87c2230d97be3/thesis/Thesis_Draft_full.md), Proposition 3.1, Theorem 3.2, Corollary 3.3. Upstream reports symbolic verification in Task 14 G; reproduce independently.

## Pinned inputs
- Bounded-Failure-Window: 99ff3d16c88d8a65b24cc32129a87c2230d97be3
- KF-Classification-Application: 000ef97eb4e6d390ffe7f954642cbf44fdec1a15
- RLT and RLT-RV: select and record exact compatible commits and toolchains before execution.

## Mathematical target
For positive lambda, Sigma, Pi and nonnegative G, define F = Sigma/lambda, nu = 2 F Pi/lambda, q = G/(F Pi), variance = (Sigma + G^2/(2 Pi))/(lambda + G), V = (1 + nu q^2/4)/(1 + nu q/2). Prove variance/F = V; prove both denominators positive; prove V - 1 = nu*q*(q-2)/(4+2*nu*q); prove V > 1 iff q > 2. Include q=0 and q=2 equality cases. These are proposed algebraic theorem domains, to be checked against the source and author. Do not claim proof of the stochastic model from an algebraic proof conditional on its variance expression. Scope: scalar stationary continuous-time white-noise relay; no colored or sampled noise claims.

## Acceptance and evidence
Record exact source passages, definitions, units, domain assumptions and statement-to-code mapping. Preserve upstream files. Pin Lean/mathlib and compiler versions; no sorry, admit or new axioms; print and audit axioms. Add negative controls for wrong coefficients, missing positivity and changed crossing threshold, with explicit counterexamples where applicable; distinguish false statements from failed proof scripts. Record exact commands, stdout/stderr, exit codes, hashes and clean-clone replay. Distinguish PASS, FAIL, UNSUPPORTED and TIMEOUT; use INCONCLUSIVE for missing evidence, not as a pass. Independently replay via RLT-RV and compatible checker/export versions; publish disagreements and unsupported declarations. No claim of physical validation from simulation or algebra.

## Stages
1. 001A: register source and reproduce Task 14 G and baseline verification commands from upstream documentation.
2. 001B: implement exact real-number Lean definitions and prove the identities above. Audit and replay.
3. 001C: after review, consider optimal envelope (Prop. 3.5), with separate assumptions and evidence. Do not expand to classification completeness yet.
4. 001D: coordinate classifier correspondence in [companion fork](https://github.com/thinkthoughts/KF-Classification-Application/tree/rlt-kf-001).
5. 001E: package independent verification evidence.

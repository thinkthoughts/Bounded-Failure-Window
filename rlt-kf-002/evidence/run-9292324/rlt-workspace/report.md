# Correlation time at matched variance (Proposition 6.10, Counterexample 6.11): exact real algebra and analysis

Workspace `RLT-KF-002`, executed as **developer**. Derived from freeze manifest `6838524de42317227d0b5b373967c31784473f119ed2862d4482a1f5b615ee28`.

**Question.** Do the Lean proofs establish the registered statements on the positive root, its monotonicity and unimodality, the maximum, the reciprocal symmetry, the two ratio asymptotics, the failure window and its boundaries, empty failure sets and Counterexample 6.11, as statements about the printed formulas?

**Test obligations: OBLIGATIONS_SATISFIED** (7 of 7 required satisfied). This says whether the registered test obligations were met; a control is met by the negative outcome registered for it, so this is not a verdict on any statement.

## Registered and observed

| Obligation | Workflow | Role | Registered | Observed (native) | Execution | Test obligation |
|---|---|---|---|---|---|---|
| MV-VERIFY | RLT-OP-003 | claim | VERIFIED_PASS | VERIFIED_PASS | COMPLETED | SATISFIED |
| MV-DEFINITIONS | RLT-OP-003 | claim | CORRESPONDS | CORRESPONDS | COMPLETED | SATISFIED |
| MV-ENGINES | RLT-OP-003 | claim | COMPARED | COMPARED | COMPLETED | SATISFIED |
| NC-ENGINES | RLT-OP-003 | claim | COMPARED | COMPARED | COMPLETED | SATISFIED |
| CT-MAXIMUM | RLT-OP-003 | control | NOT_ESTABLISHED | NOT_ESTABLISHED | COMPLETED | SATISFIED |
| CT-ADMITTED | RLT-OP-003 | control | NOT_ESTABLISHED | NOT_ESTABLISHED | COMPLETED | SATISFIED |
| EV-INVENTORY | RLT-OP-005 | claim | INVENTORY_COMPLETE | INVENTORY_COMPLETE | COMPLETED | SATISFIED |

A satisfied control means the registered negative outcome was observed. It leaves a rejected proof rejected.

## Separate dimensions

| Obligation | Artifact identity | Proof replay | Statement | Axiom policy | Structure | Software comparison |
|---|---|---|---|---|---|---|
| MV-VERIFY | MATCH | ACCEPTED | MATCH | SATISFIED | NOT_ASSESSED | NOT_ASSESSED |
| MV-DEFINITIONS | MATCH | NOT_RUN | NOT_ASSESSED | NOT_ASSESSED | CORRESPONDS | NOT_ASSESSED |
| MV-ENGINES | MATCH | ACCEPTED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED |
| NC-ENGINES | MATCH | ACCEPTED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED |
| CT-MAXIMUM | MATCH | ACCEPTED | MISMATCH | SATISFIED | NOT_ASSESSED | NOT_ASSESSED |
| CT-ADMITTED | MATCH | ACCEPTED | MATCH | FAILED | NOT_ASSESSED | NOT_ASSESSED |
| EV-INVENTORY | MATCH | NOT_RUN | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED |

Source fidelity and physical observation are `NOT_ESTABLISHED` for every obligation.

## Evidence by kind

**Mathematical** (satisfied claims, kernel replay):
- none

**Lean export replay**:
- MV-VERIFY: VERIFIED_PASS
- MV-ENGINES: COMPARED
- NC-ENGINES: COMPARED

**Structural correspondence**:
- MV-DEFINITIONS: CORRESPONDS

**Computational**:
- EV-INVENTORY: INVENTORY_COMPLETE

**Physical** (recorded as stated):
- PH-MODEL: The differenced observation has the intensities of Propositions 6.4 and 6.10, the steady-state error covariance is the positive root of the printed Riccati equation, and that root is optimal over all estimators. Premises, recorded as stated., RECORDED_NOT_ESTABLISHED

## Open

- no unmet obligation and no missing artifact

## Limitations

- Digests identify bytes. They show neither authorship nor truth, and checking them replays no proof.
- Roles and operator names are stated by whoever ran the workspace and are not authenticated.
- Every kernel result is relative to the stated axiom set, convention and assumptions.
- Whether a formal statement says what its written source says is not established here.
- Comparative results cover the registered cases only, and the sandbox is meant for trusted fixtures, not hostile code.
- Every Lean statement is exact algebra or real analysis about the printed formulas. None mentions a stochastic process.
- ChallengeT.lean is extracted mechanically from the statement lines of MatchedVariance.lean; that it says what the thesis says is a reading, recorded in CORRESPONDENCE.md and open to review.
- The RLT kernel checks arithmetic of the natural numbers. It has no real-number theory, so it establishes nothing here.
- Both engines read one export written by one exporter.
- The obligations follow the accepted 001C registration; their expected outcomes were fixed before the RLT-KF-002 workspace ran.

## Independent replay

Export a package, then, elsewhere:

```sh
rlt-sdk workspace inspect PACKAGE.zip --expect-manifest 6838524de42317227d0b5b373967c31784473f119ed2862d4482a1f5b615ee28
rlt-sdk workspace replay PACKAGE.zip --out NEW_DIRECTORY --expect-manifest 6838524de42317227d0b5b373967c31784473f119ed2862d4482a1f5b615ee28 --allow-exec
```

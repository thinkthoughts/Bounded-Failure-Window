# Derivatives and optimal envelope of the Normal Form: exact real algebra and analysis

Workspace `RLT-KF-001C`, executed as **developer**. Derived from freeze manifest `cc95804a8950b067264a40460d911f9b536c4b4e9360c2ed7e1434ea5e6a020e`.

**Question.** Do the Lean proofs establish the registered statements on the partial derivatives, the stationary point q\*, the envelope V(nu, q\*) = q\*, monotonicity and boundary behaviour, and the algebraic parts of Proposition 3.5 and Lemma 3.6, as statements about the printed formulas, on the 001B definitions?

**Test obligations: OBLIGATIONS_SATISFIED** (7 of 7 required satisfied). This says whether the registered test obligations were met; a control is met by the negative outcome registered for it, so this is not a verdict on any statement.

## Registered and observed

| Obligation | Workflow | Role | Registered | Observed (native) | Execution | Test obligation |
|---|---|---|---|---|---|---|
| ENV-VERIFY | RLT-OP-003 | claim | VERIFIED_PASS | VERIFIED_PASS | COMPLETED | SATISFIED |
| ENV-DEFINITIONS | RLT-OP-003 | claim | CORRESPONDS | CORRESPONDS | COMPLETED | SATISFIED |
| ENV-ENGINES | RLT-OP-003 | claim | COMPARED | COMPARED | COMPLETED | SATISFIED |
| NC-ENGINES | RLT-OP-003 | claim | COMPARED | COMPARED | COMPLETED | SATISFIED |
| CT-ENVELOPE | RLT-OP-003 | control | NOT_ESTABLISHED | NOT_ESTABLISHED | COMPLETED | SATISFIED |
| CT-ADMITTED | RLT-OP-003 | control | NOT_ESTABLISHED | NOT_ESTABLISHED | COMPLETED | SATISFIED |
| EV-INVENTORY | RLT-OP-005 | claim | INVENTORY_COMPLETE | INVENTORY_COMPLETE | COMPLETED | SATISFIED |

A satisfied control means the registered negative outcome was observed. It leaves a rejected proof rejected.

## Separate dimensions

| Obligation | Artifact identity | Proof replay | Statement | Axiom policy | Structure | Software comparison |
|---|---|---|---|---|---|---|
| ENV-VERIFY | MATCH | ACCEPTED | MATCH | SATISFIED | NOT_ASSESSED | NOT_ASSESSED |
| ENV-DEFINITIONS | MATCH | NOT_RUN | NOT_ASSESSED | NOT_ASSESSED | CORRESPONDS | NOT_ASSESSED |
| ENV-ENGINES | MATCH | ACCEPTED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED |
| NC-ENGINES | MATCH | ACCEPTED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED |
| CT-ENVELOPE | MATCH | ACCEPTED | MISMATCH | SATISFIED | NOT_ASSESSED | NOT_ASSESSED |
| CT-ADMITTED | MATCH | ACCEPTED | MATCH | FAILED | NOT_ASSESSED | NOT_ASSESSED |
| EV-INVENTORY | MATCH | NOT_RUN | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED |

Source fidelity and physical observation are `NOT_ESTABLISHED` for every obligation.

## Evidence by kind

**Mathematical** (satisfied claims, kernel replay):
- none

**Lean export replay**:
- ENV-VERIFY: VERIFIED_PASS
- ENV-ENGINES: COMPARED
- NC-ENGINES: COMPARED

**Structural correspondence**:
- ENV-DEFINITIONS: CORRESPONDS

**Computational**:
- EV-INVENTORY: INVENTORY_COMPLETE

**Physical** (recorded as stated):
- PH-MODEL: Proposition 3.1 (the printed formula is the relay's stationary variance) and the Kalman-Bucy reading of Proposition 3.5 (the Riccati root is the optimal error over all estimators). Premises, recorded as stated., RECORDED_NOT_ESTABLISHED
- PH-AUDIT: E-ORTH (orthogonal sensory and process noises) and E-POS (Sigma, lambda \> 0), reported by the author from an external audit that was not available and was not reviewed., RECORDED_NOT_ESTABLISHED

## Open

- no unmet obligation and no missing artifact

## Limitations

- Digests identify bytes. They show neither authorship nor truth, and checking them replays no proof.
- Roles and operator names are stated by whoever ran the workspace and are not authenticated.
- Every kernel result is relative to the stated axiom set, convention and assumptions.
- Whether a formal statement says what its written source says is not established here.
- Comparative results cover the registered cases only, and the sandbox is meant for trusted fixtures, not hostile code.
- Every Lean statement is exact algebra or real analysis about the printed formulas. None mentions a stochastic process.
- ChallengeC.lean is extracted mechanically from the statement lines of Envelope.lean; that it says what the thesis says is a reading, recorded in CORRESPONDENCE.md and open to review.
- The RLT kernel checks arithmetic of the natural numbers. It has no real-number theory, so it establishes nothing here.
- Both engines read one export written by one exporter.
- The obligations follow the accepted 001B registration; their expected outcomes were fixed before the 001C workspace ran.

## Independent replay

Export a package, then, elsewhere:

```sh
rlt-sdk workspace inspect PACKAGE.zip --expect-manifest cc95804a8950b067264a40460d911f9b536c4b4e9360c2ed7e1434ea5e6a020e
rlt-sdk workspace replay PACKAGE.zip --out NEW_DIRECTORY --expect-manifest cc95804a8950b067264a40460d911f9b536c4b4e9360c2ed7e1434ea5e6a020e --allow-exec
```

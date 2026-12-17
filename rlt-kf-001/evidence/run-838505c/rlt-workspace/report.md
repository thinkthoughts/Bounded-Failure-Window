# Normal Form of the white-noise relay: exact real algebra

Workspace `RLT-KF-001B`, executed as **developer**. Derived from freeze manifest `a7c6a4019d260e9856dad046361e9297de3ae3b05cfdefe6f4d740d287ed4d80`.

**Question.** Do the Lean proofs establish the registered statements of Theorem 3.2 and Corollary 3.3, boundary cases included, as statements about the printed variance formula?

**Test obligations: OBLIGATIONS_SATISFIED** (7 of 7 required satisfied). This says whether the registered test obligations were met; a control is met by the negative outcome registered for it, so this is not a verdict on any statement.

## Registered and observed

| Obligation | Workflow | Role | Registered | Observed (native) | Execution | Test obligation |
|---|---|---|---|---|---|---|
| NF-VERIFY | RLT-OP-003 | claim | VERIFIED_PASS | VERIFIED_PASS | COMPLETED | SATISFIED |
| NF-DEFINITIONS | RLT-OP-003 | claim | CORRESPONDS | CORRESPONDS | COMPLETED | SATISFIED |
| NF-ENGINES | RLT-OP-003 | claim | COMPARED | COMPARED | COMPLETED | SATISFIED |
| NC-ENGINES | RLT-OP-003 | claim | COMPARED | COMPARED | COMPLETED | SATISFIED |
| CT-THRESHOLD | RLT-OP-003 | control | NOT_ESTABLISHED | NOT_ESTABLISHED | COMPLETED | SATISFIED |
| CT-ADMITTED | RLT-OP-003 | control | NOT_ESTABLISHED | NOT_ESTABLISHED | COMPLETED | SATISFIED |
| EV-INVENTORY | RLT-OP-005 | claim | INVENTORY_COMPLETE | INVENTORY_COMPLETE | COMPLETED | SATISFIED |

A satisfied control means the registered negative outcome was observed. It leaves a rejected proof rejected.

## Separate dimensions

| Obligation | Artifact identity | Proof replay | Statement | Axiom policy | Structure | Software comparison |
|---|---|---|---|---|---|---|
| NF-VERIFY | MATCH | ACCEPTED | MATCH | SATISFIED | NOT_ASSESSED | NOT_ASSESSED |
| NF-DEFINITIONS | MATCH | NOT_RUN | NOT_ASSESSED | NOT_ASSESSED | CORRESPONDS | NOT_ASSESSED |
| NF-ENGINES | MATCH | ACCEPTED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED |
| NC-ENGINES | MATCH | ACCEPTED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED |
| CT-THRESHOLD | MATCH | ACCEPTED | MISMATCH | SATISFIED | NOT_ASSESSED | NOT_ASSESSED |
| CT-ADMITTED | MATCH | ACCEPTED | MATCH | FAILED | NOT_ASSESSED | NOT_ASSESSED |
| EV-INVENTORY | MATCH | NOT_RUN | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED | NOT_ASSESSED |

Source fidelity and physical observation are `NOT_ESTABLISHED` for every obligation.

## Evidence by kind

**Mathematical** (satisfied claims, kernel replay):
- none

**Lean export replay**:
- NF-VERIFY: VERIFIED_PASS
- NF-ENGINES: COMPARED
- NC-ENGINES: COMPARED

**Structural correspondence**:
- NF-DEFINITIONS: CORRESPONDS

**Computational**:
- EV-INVENTORY: INVENTORY_COMPLETE

**Physical** (recorded as stated):
- PH-MODEL: Proposition 3.1: the relay's stationary error is an Ornstein-Uhlenbeck process and its variance is the printed formula. A premise of this study, recorded as stated., RECORDED_NOT_ESTABLISHED

## Open

- no unmet obligation and no missing artifact

## Limitations

- Digests identify bytes. They show neither authorship nor truth, and checking them replays no proof.
- Roles and operator names are stated by whoever ran the workspace and are not authenticated.
- Every kernel result is relative to the stated axiom set, convention and assumptions.
- Whether a formal statement says what its written source says is not established here.
- Comparative results cover the registered cases only, and the sandbox is meant for trusted fixtures, not hostile code.
- Every Lean statement is exact algebra about the variance formula. None mentions a stochastic process.
- That Challenge.lean says what the thesis says is a reading, recorded in CORRESPONDENCE.md and open to review.
- The RLT kernel itself checks arithmetic of the natural numbers. It has no real-number theory, so it establishes nothing here.
- Both engines read one export written by one exporter.
- The registration was written after an exploratory replay of the solution export in the same session; its expectations are those of that run, and it is no pre-registration.

## Independent replay

Export a package, then, elsewhere:

```sh
rlt-sdk workspace inspect PACKAGE.zip --expect-manifest a7c6a4019d260e9856dad046361e9297de3ae3b05cfdefe6f4d740d287ed4d80
rlt-sdk workspace replay PACKAGE.zip --out NEW_DIRECTORY --expect-manifest a7c6a4019d260e9856dad046361e9297de3ae3b05cfdefe6f4d740d287ed4d80 --allow-exec
```

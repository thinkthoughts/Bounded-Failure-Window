# RLT-KF-002 evidence report: correlation time at matched variance

22 December 2026. Branch `rlt-kf-002` from the accepted 001C documentation baseline `4fb4059d`. Registration commit `6b2210cf` (before any proof or check); implementation commit `41d72f0`, runner corrections `3423f4f` and `9292324` (see "Runs that failed"). Recorded clean-clone developer run: [`evidence/run-9292324`](evidence/run-9292324).

**Result.** Proposition 6.10, as statements about the printed formulas, holds as printed for λ, Σ, v, τ > 0. The variance equation has exactly one positive root, the printed closed form, the degenerate case A = 0 included. P strictly decreases in A, strictly rises on (0, 1/λ], strictly falls on [1/λ, ∞), and takes its maximum Σv/(Σ + λv) only at 1/λ. It is symmetric in log τ, and both "~" relations hold as ratio limits. For 0 < R² < P_max the failure set is exactly (τ₋, τ₊) with 0 < τ₋ < 1/λ < τ₊ and τ₋τ₊ = 1/λ²; it is empty exactly when R² ≥ P_max. Counterexample 6.11 follows in this scope. Lean's kernel accepts all 46 registered statements from its three standard axioms; OxiLean and Nanoda accept the same export. 27 altered statements are refuted.

**Status.** Developer-side replay complete, 32 of 32 steps PASS from a clean clone of `9292324`. **Independent VPS acceptance: 32/32 PASS (Dan Hawkley).** Author reading: all ten [questions](AUTHOR_QUESTIONS.md) accepted; [recipient-relayed response](AUTHOR_READING.md) recorded. Separate RV import/reconciliation passed on the VPS; the frozen VPS matrix is unchanged.

**Boundary.** The proofs mention no stochastic process. The intensities of the differenced observation, the Riccati equation as a statement about the error covariance, and optimality over all estimators are premises. No physical claim follows.

## What each kind of evidence shows

| Kind | Evidence | Outcome | Reaches |
|---|---|---|---|
| Source identity | 18 passages in 6 files held to SHA-256 | PASS | which text was read |
| Order of work | registration commit holds no proof or check; its text is unchanged above the change list | PASS | targets and controls preceded the proofs |
| Baseline | branch against `99ff3d16` and `4fb4059d` | PASS: only `rlt-kf-002/` added | earlier proofs, registrations and sealed evidence untouched |
| Upstream Task 10 | T10.1 symbolic rows; T10.6 and its diagnosis | REPRODUCED, recorded verdicts included: T10.1 FAIL (24/26, both outside section 6.2), T10.6 FAIL (zero-limit criterion only) | the identities on positive symbols; 1,000 parameter sets |
| Upstream Task 13 | C2 rows 15 and 16, recomputed | REPRODUCED: 200,000 classifications, equal counts | class sets on 1,000 parameter sets each |
| Independent check | exact arithmetic in Q(√D) on 4,000 rational sets, over 10,000 window-membership decisions; ratio asymptotics at 120 digits; 21 altered formulas | PASS | Lean-free and upstream-free confirmation |
| Premise, supporting only | a Wiener-filter value derived here (2,000 sets, 90 digits or better); exact Gaussian conditional variance from finitely many samples, converging to the root from above | agrees | makes the premise plausible; proves nothing about it |
| Formal proof | 46 registered statements | PROVED | section 3 of [`CORRESPONDENCE.md`](CORRESPONDENCE.md) |
| False statements | 27 refutations by explicit witness, 2 dependent on a/0 = 0 | PROVED | coefficients, root choice, hypotheses, symmetry, asymptotic constants, window boundaries |
| Failing scripts | 3 rejected by Lean, 2 refused by the audit | as registered | a rejection says nothing about truth: FS-T01 states a true theorem |
| Axioms | 90 theorems, 127 constants | `propext`, `Classical.choice`, `Quot.sound` | no `sorry`, no added axiom |
| Kernel replay | `leanchecker` on both modules | PASS | Lean's kernel again |
| Export replay | OxiLean and Nanoda: 18,157 records (proofs), 16,485 (refutations) | every record verified by both (Nanoda reports per declaration: 19,444 and 17,705); 0 rejected, 0 unsupported, 0 engine errors | two other kernels, one shared export |
| Statement correspondence | 46 closure digests; SDK MV-VERIFY, MV-DEFINITIONS | equal; VERIFIED_PASS, CORRESPONDS | the kernel accepted exactly the statements of `ChallengeT.lean` |
| Source fidelity | reading, [`CORRESPONDENCE.md`](CORRESPONDENCE.md) | Author reading accepted; frozen RV CLAIMED_PASS | author reconciliation passed; human correspondence |
| Stochastic derivation, optimality | none | NOT_RUN | |
| Physical correspondence | none | NOT ESTABLISHED | |

## Negative controls

| Kind | Controls |
|---|---|
| Coefficients | B = 2(Σ + λv); C = 2Σv; discriminant B² + AC; A without its square; A without 1/τ (NC-T01–03, 11, 12) |
| Root selection | conjugate root 2C/(B − √…), which solves the equation and is −4 at the reference point; textbook form at A = 0 †; uniqueness without positivity (NC-T04–06) |
| Hypotheses | A < 0 (two positive roots); C = 0 (none); λ < 0 (maximum not attained); τ = 0 †; R² = 0 (NC-T07–10, 27) |
| Symmetry, direction | partner 1/(λτ); linear symmetry; P increasing in A (NC-T13–15) |
| Maximum | position 1/λ²; value Σv/(Σ + v) (NC-T16, 17) |
| Asymptotics | constant 1 for 2 at 0⁺; factor 1/λ dropped at ∞; ordinary limit taken for the ratio limit (NC-T18–20) |
| Window | A_R with R² for R⁴; radicand A_R(2λ + A_R); product 1/λ; closed window; weak failure convention at P_max; window for every R² < F (NC-T21–26) |

† depends on Lean's a/0 = 0.

## RLT SDK and RLT-RV

| Interface | Outcome |
|---|---|
| Backends ([record](evidence/run-9292324/backends.json)) | rlt-sdk 0.1.0.dev3 and rlt-rv 0.4.0 at `e3d413b8`; oxilean-verify 0.1.7 from `906967a9`; Nanoda `7aa17cf6`, variant `pinned` |
| RLT SDK workspace `RLT-KF-002` | 7 of 7 obligations satisfied, two of them controls: the proof of P_max is refused for Σv/(Σ + v), and an admitted proof is refused by the axiom policy |
| Package replay | REPRODUCED |
| RLT-RV matrix | K2-R01 to R08 VERIFIED_PASS; K2-R09 (source reading) CLAIMED_PASS; optional K2-R10 (stochastic derivation, optimality) and K2-R11 (physical validity) UNRESOLVED. Overall **INCOMPLETE**, as registered |
| RLT kernel | UNSUPPORTED for these statements: it checks natural-number arithmetic. This is a limit of scope, not a failure |

Freeze manifest of the recorded run: `6838524de42317227d0b5b373967c31784473f119ed2862d4482a1f5b615ee28`. Manifests cover run records and differ between runs. The accepted 001C SDK baseline was used unchanged; **no newer integration was compared**.

## Findings for John

**Mathematical.** No error was found in Proposition 6.10 or Counterexample 6.11.

1. **v > 0 is unprinted and needed.** At v = 0 the equation has no positive root (NC-T08). Author question 1.
2. **The printed root form is the right one to print.** It covers A = 0, exactly where the maximum sits; the textbook form is 0/0 there (NC-T05).
3. **The optimal window lies strictly below the floor** (derived, KT-P2, KT-X4). P_max = Fv/(F + v), so P_max < F and P_max < v. Along this sweep the optimal filter can fail a tolerance, and never by exceeding F. Author question 9.
4. **Slow approach to the asymptotes** (numerical, not a registered target): 1 − P/(2√(Σvτ)) ≈ ((Σ + λv)/√(λΣv))·√(λτ), with coefficient at least 2. The relation is within 1 % only for λτ below about 2.5·10⁻⁵, by symmetry above about 4·10⁴.

**Computational.**

5. **T10.6's bound is asymptotic.** "P/P_max ≥ 4·10⁻⁶" at λτ = 10^∓12 is slightly too strong: at λ = Σ = v = 1 the value is 3.999992·10⁻⁶, consistent with the recorded minimum 3.99999·10⁻⁶. The attribution (criterion) stands. Author question 10.
6. **Task 13 reruns can return stored results.** `t13_audit_classes.py` returns an existing `c2_rows/row_NN.json` without recomputing, and those files are committed. A rerun in a fresh clone therefore prints PASS from the record. Our replay deletes the files first; upstream may want a `--fresh` option or a printed notice.

## Findings for RLT tooling

7. **Statement digests depend on binder names chosen by the exporter.** lean4export writes one copy of terms that differ in binder names only, with the names it met first. `statement_closure_sha256` covers binder names, so proofs met earlier in an export change the digest of an unchanged statement: 36 of 46 differed between the plain proof and challenge exports. The accepted SDK shows the cause itself: on `rootP`, `errP` and `failureSet` its `kernel` profile gives CORRESPONDS and its `strict` profile DIFFERS. The effect fails closed. Workaround here, disclosed in the registration's change list: both exports open with the same definitions and library constants; all 46 digests then agree. A binder-insensitive digest is worth an RLT-RV requirement. The SDK was not modified.

## Runs that failed

- **Clean-clone run of `41d72f0`: FAIL** ([log](evidence/failed-runs/run-41d72f0.log)). The committed `reproduce.py` still held the inherited 001C step list, because an edit had aborted unnoticed. Fixed in `3423f4f`.
- **Clean-clone run of `3423f4f`: stopped by us** ([log](evidence/failed-runs/run-3423f4f-stopped.log)). The combined `leanchecker` step ended without output while the machine (8 GB) reported a process killed for lack of memory. Rerun alone, the same check passed on each module and on both together (peak 2.9 and 3.7 GiB). `9292324` checks one module at a time and reports a step ended by a signal as KILLED, which makes a run INCONCLUSIVE instead of FAIL.
- Both fixes change `scripts/reproduce.py` only: no proof, statement, control or registered digest.
- During development, plain exports gave unequal statement digests (finding 7); this was seen before any SDK workspace or RLT-RV run.

## Limits

- `ChallengeT.lean` is extracted from the statement lines of the proof file. That it says what the thesis says is a reading by the party that wrote the proofs (Claude), and is now confirmed by the author in a recipient-relayed reading.
- The expected outcomes follow the accepted 001C registration and were fixed before the SDK workspace ran. An exploratory workspace and RV run in the same session preceded the recorded run, with the same outcomes.
- All engines read one export from one exporter; Mathlib came from its public cache.
- OxiLean and Nanoda were built in this session from the pinned sources. Their executable digests differ from those of the VPS installation, which establishes neither identity nor difference of behaviour.
- The clean clone was taken from the local repository on the development machine.
- Counterexample 6.11 compares with Theorem 3.4 and Theorem 6.6; those comparisons are cited, not verified here.

## External audit

[`EXTERNAL_AUDIT_ROUND_2.md`](../rlt-kf-001c/EXTERNAL_AUDIT_ROUND_2.md) was read as context. Noah Cohen's audit is supplementary research evidence, not an RLT verification result. As summarized there, it lists no finding against Proposition 6.10 or Counterexample 6.11; the audit report itself was not available here. Finding 6 touches the same area as F-06 and F-16–18 (stale artifacts) and was found independently. The v1.2 revisions and Lemma 7.6a were not started.

## Independent VPS acceptance

The single command is in [`README.md`](README.md). Dan Hawkley completed the independent VPS replay; see the published evidence below.

## Author response and follow-up

Holder accepted all ten readings, confirmed the omitted v > 0 scope phrase for the journal version and agreed the Task 10 criterion wording needs correction without changing the frozen preregistration. He welcomes the derived remark and clarified that the below-floor conclusion applies only to the optimal filter, not the relay. He also supplied a Gaussian-process argument for single-observation optimality and no smoother improvement at matched correlation time; see [separate follow-up](MATCHED_VARIANCE_REMARK.md). This argument is not included in the accepted 46 Lean statements; no stochastic or physical requirement is upgraded. The next agreed task remains Lemma 7.6a.

The [reconciliation helper](scripts/reconcile_author_reading.py) uses the accepted VPS exports and adds a separate human reading. It does not rebuild Lean or regenerate exports.

## AI disclosure

Claude (Anthropic) wrote the registration, Lean files, scripts, registers and this report, and ran the developer commands at the direction of Dan Hawkley. Dan operated the independent VPS replay; ChatGPT prepared the author-reading summary, follow-up note and reconciliation helper.

## Independent VPS acceptance evidence

Clean pinned source: `9292324dcc1c9cbdf42241bf0fadca625a6b3a94`.

32/32 stages PASS; zero local changes; exit 0.

[Sealed VPS acceptance evidence](evidence/vps-acceptance/).

Manifest SHA-256:
`b6f81815587cd81b999b1f3610ba4003e1e91c8577a3deb918764ab05c586f7f`.

Eight requirements VERIFIED_PASS; K2-R09 CLAIMED_PASS
in the original sealed matrix. The author now confirms all ten readings; separate RV import/reconciliation passed. Overall RLT-RV remains INCOMPLETE.

## Published author reconciliation

[Sealed evidence](evidence/author-reconciliation/).

Manifest SHA-256: `856348cc35f6b6191343836cc58c9e41fb3a793afaf1e82580b2a960e189e641`.

All ten author readings accepted. K2-R09 records both
author and implementer PASS readings; consolidated
CLAIMED_PASS. Machine status remains INCOMPLETE.

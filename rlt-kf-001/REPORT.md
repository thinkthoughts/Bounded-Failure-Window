# RLT-KF-001A/B evidence report: Normal Form

17 December 2026. Branch `rlt-kf-001`, implementation commit `838505cc63c4`. Recorded run: [`evidence/run-838505c`](evidence/run-838505c).

**Result.** Theorem 3.2 and Corollary 3.3 hold as exact algebra about the printed variance formula, for λ, Σ, Π > 0 and G ≥ 0, with equality exactly at q = 0 and q = 2. Lean's kernel accepts the proofs from its three standard axioms, and two further checkers, OxiLean and Nanoda, accept the same export. Task 14 Part G reproduces, and an independent check that shares no code with it agrees.

**Status (18 December 2026).** Developer run retained at its original pin. Dan Hawkley independently reproduced all 23 registered computational stages on a separate VPS (20 core + 3 SDK/RV stages, two runs) from clean commit `75b4136c08e565343364a354ffa516c11ab36846`. The 11-file sealed acceptance manifest was checked before publication. John Holder signed off on the author reading; a recipient-relayed summary and separate RLT-RV submission record that response. RLT-RV remains machine-INCOMPLETE (7/8 mandatory VERIFIED_PASS; KF-R08 CLAIMED_PASS with both readings; optional KF-R09 UNRESOLVED).

- [Sealed VPS acceptance evidence](evidence/vps-acceptance/), including core summary, SDK logs, original RV matrix, backend hashes, environment and SHA256SUMS. Manifest SHA-256: `7ff04425b8144060207795d7d3dd1e80b8cc804b122c9c59944c339b321b2c6b`.
- [Author-reading record and reconciled matrix](evidence/author-reconciliation/). The reading is not a machine semantic check or a cryptographically signed author submission.
- The independent VPS operator used installed SDK dev3 backends; recorded binary fingerprints establish binary identity, not source-to-binary provenance. Developer export record counts below remain developer-run counts.

**Boundary.** Proposition 3.1 says that the formula is the stationary variance of the relay. That is a premise here. The proofs mention no stochastic process, and no claim about a physical system follows from them.

## For the author: the sign of G

Corollary 3.3 says "whatever λ, Σ and Π are" and leaves G unmentioned. The statement needs G ≥ 0, which Theorem 5.1 prints. A stationary variance needs only λ + G > 0, and at λ = Σ = Π = 1, G = −1/2 the formula gives 9/4 > 1 = F with q = −1/2. On λ + G > 0 the exact condition is G < 0 or G > 2FΠ, proved as `floor_lt_variance_iff_of_den_pos`. Holder acknowledged the omitted gain convention and has prepared a scope sentence for the journal version; exact wording was not supplied.

## What each kind of evidence shows

| Kind | Evidence | Outcome | Reaches |
|---|---|---|---|
| Source identity | 12 passages and the file held to SHA-256 | PASS | which text was read |
| Upstream files | 99ff3d16 against the branch | PASS, none touched | this branch only adds files |
| Upstream reproduction | Part G rerun at the pinned versions | PASS, result file byte-identical | G1 to G6 as upstream states them |
| | T1 symbolic rerun, with T1.1 and T1.8 | PASS | algebra of 3.1 and 3.3 upstream |
| Independent symbolic check | 22 identities, 7 altered formulas, 12,000 exact rational points | PASS | Part G, plus 3.3 and D/(2a) for 3.1 |
| Formal proof | 25 theorems | PROVED | section 4 of the register |
| False statements | 13 refutations by counterexample | PROVED | the coefficients, threshold and hypotheses matter |
| Failed scripts | 3 rejected by Lean, 2 refused by the audit | as registered | a rejection alone says nothing about truth: FS-01 states a true theorem |
| Axioms | 39 theorems, 90 constants | `propext`, `Classical.choice`, `Quot.sound` | no `sorry`, no added axiom |
| Kernel replay | `leanchecker` on both proof files | PASS | Lean's kernel again |
| Export replay | OxiLean and Nanoda on 11,824 records (proofs) and 11,930 (refutations) | agree on every record; 0 unsupported, 0 rejected | two other kernels, one shared export |
| Source fidelity | reading, [`CORRESPONDENCE.md`](CORRESPONDENCE.md) and [author response](evidence/author-reconciliation/author-reading.md) | AUTHOR READING ACCEPTED; RV CLAIMED_PASS | human correspondence, not machine verification |
| Stochastic model | none | NOT_RUN | |
| Physical correspondence | none | NOT ESTABLISHED | |

## Negative controls

| Change | Control | Counterexample |
|---|---|---|
| Numerator νq²/2 | NC-01 | λ=Σ=Π=G=1: 3/4 against 1 |
| Denominator νq/4 | NC-02 | the same point: 3/4 against 1 |
| ν without its factor 2 | NC-03 | the same point: 3/4 against 5/6 |
| Excess denominator 2 + 2νq | NC-04 | ν=q=1: −1/4 against −1/6 |
| Threshold 1; threshold 3 | NC-05, NC-06 | ν=1 with q=3/2 (25/28); q=5/2 (41/36) |
| q ≥ 2 for q > 2; both sides weakened | NC-07, NC-08 | q=2; q=0 |
| ν = 0; ν < 0 | NC-09, NC-10 | ν=0, q=3; ν=−1, q=1 |
| G ≥ 0 weakened to λ + G > 0 | NC-11 | λ=Σ=Π=1, G=−1/2 |
| λ < 0 | NC-12 | λ=−1, Σ=Π=1, G=2 |
| Π = 0 | NC-13 | depends on Lean's `a / 0 = 0` |

## RLT SDK and RLT-RV

| Interface | Outcome |
|---|---|
| RLT SDK workspace `RLT-KF-001B` (registration `8178f3c9…c05f`) | 7 of 7 obligations satisfied, two of them controls. The proof of threshold 2 is refused for threshold 1, and an admitted proof is refused by the axiom policy |
| Package replay | REPRODUCED on developer machine; independently reproduced as one stage of the VPS run |
| RLT-RV matrix | KF-R01 to R07 VERIFIED_PASS. KF-R08 (source reading) CLAIMED_PASS. KF-R09 (stochastic model) UNRESOLVED. Overall **INCOMPLETE** under current machine rules; KF-R08 now also has an author-reading PASS, not a semantic engine check |
| RLT kernel | UNSUPPORTED for these statements: it checks arithmetic of natural numbers. It was built and identified, and gives no verdict here |

Freeze manifest of the recorded run: `a7c6a4019d260e9856dad046361e9297de3ae3b05cfdefe6f4d740d287ed4d80`. The package is about 200 MB and stays out of git. `scripts/reproduce.py` rebuilds the exports with the registered digests and a new package with its own manifest.

## Found along the way

1. **Coverage of Part G.** It checks Theorem 3.2 and has no row for Corollary 3.3 or Proposition 3.1. The thesis and its register say so correctly; the roadmap sentence is wider. Upstream checks 3.3 in T1.8 and T8.1(c).
2. **RLT-RV, partial target lists.** The first RV run left the five Lean requirements BLOCKED. The OxiLean adapter asks every challenge declaration that is no target to be identical, and each request named only some of the admitted theorems. It failed closed, as it should. Its message, "a definition the statement rests on differs", is misleading, because the statement digests were equal. The requests now use registered statement digests. A clearer message would be a small improvement to RLT-RV.
3. **Exporter version.** OxiLean 0.1.7 names the exporter of Lean v4.37.0-rc1. The exports come from v4.37.0, with the same format 3.1.0, and were read without an unsupported record.

## Limits

- The statements in `Challenge.lean` were written, and compared with the thesis, by the same party that wrote the proofs (Claude).
- The SDK registration was written after an exploratory replay in the same session. It is no pre-registration.
- All engines read one export from one exporter. Mathlib came from its public build cache; the two export replays check every Mathlib declaration the theorems use.
- The limits F and H in Proposition 3.1 are registered and unformalized.
- The clean clone was taken from the local repository on the machine of development. The SDK, OxiLean and Nanoda builds made there were reused.

## Next

VPS replay and author reading are complete for the algebraic scope. Share the pinned evidence; keep the stochastic derivation and physical correspondence separate. Backend source-to-binary provenance remains to be reconciled.

Stages 001C to 001E, the classification theorem and sensor fusion are untouched.

## AI disclosure

Claude (Anthropic) wrote the Lean files, scripts, register and this report, and ran every command, at the direction of Dan Hawkley. That describes the original developer run. Dan Hawkley subsequently operated the independent VPS replay; John Holder reviewed and accepted the author reading. ChatGPT prepared the publication and reconciliation procedure.

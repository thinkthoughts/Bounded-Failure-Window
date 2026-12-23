# RLT-KF-001C evidence report: derivatives and optimal envelope

19 December 2026. Branch `rlt-kf-001c` from the accepted evidence baseline `fe9c1f04`. Registration commit `c36b700` (before any 001C proof); implementation commit `72a5c93`. Recorded clean-clone run: [`evidence/run-72a5c93`](evidence/run-72a5c93).

**Result.** On the accepted 001B definitions, the two partial derivatives of section 3.2 hold as printed; on ν > 0, q ≥ 0, ∂𝒱/∂q vanishes exactly at q⋆ = 2/(1 + √(1 + ν)); 𝒱(ν, q⋆) = q⋆; q⋆ is the unique minimiser of the section over q ≥ 0, which strictly decreases on [0, q⋆] and strictly increases on [q⋆, ∞); 0 < q⋆ < 1, q⋆ strictly decreasing with limits 1 and 0; and the algebraic parts of Proposition 3.5 and Lemma 3.6 hold. Lean's kernel accepts all 57 registered statements from its three standard axioms; OxiLean and Nanoda accept the same export. 22 altered statements are refuted. An independent exact check, sharing no code with Lean or upstream, agrees.

**Status.** Independent VPS reproduction PASS: 26/26 stages from clean commit `b76bd4f1fdbb69728a0cde52720f0dd143ff89ef`. Operator: Dan Hawkley. [Sealed VPS acceptance evidence](evidence/vps-acceptance/). John Holder confirmed all eight [author questions](AUTHOR_QUESTIONS.md) on December 20, 2026; see [recipient-relayed author reading](AUTHOR_READING.md). Separate RV import/reconciliation passed on the VPS with both author and implementer readings recorded; the frozen VPS matrix is unchanged.

**Boundary.** Proposition 3.1, the covariance reading of the Riccati equation and Kalman–Bucy optimality over all estimators are premises. The proofs mention no stochastic process. E-ORTH and E-POS were registered as reported during the developer run. The first audit was subsequently received and registered separately; Holder confirmed Π > 0 as part of the standing assumptions λ, Σ, Π > 0, G ≥ 0. The later [thesis audit round 2](EXTERNAL_AUDIT_ROUND_2.md) is separate from this formalization. No physical claim follows.

## What each kind of evidence shows

| Kind | Evidence | Outcome | Reaches |
|---|---|---|---|
| Source identity | 14 passages (11 thesis, 3 upstream script) and 3 files held to SHA-256; the 001A/B register rechecked | PASS | which text was read |
| Upstream and baseline | branch against `99ff3d16` and against `fe9c1f04` | PASS: only `rlt-kf-001c/` added | no upstream file, no 001A/B file or evidence touched |
| Upstream reproduction | Task 14 Part G rerun at pinned SymPy, G2 and G4 rows named | PASS | the identities as upstream states them, on positive symbols |
| Independent exact check | 22 identities, 10 altered formulas, 20,000 exact rational sign/envelope tests, 6,285 monotonicity pairs | PASS | Lean-free confirmation of every algebraic row |
| Formal proof | 57 registered statements (75 theorems with helpers) | PROVED | section 4 of [`CORRESPONDENCE.md`](CORRESPONDENCE.md) |
| False statements | 22 refutations by explicit witness, 2 of them convention-dependent | PROVED | coefficients, signs, root, envelope, hypotheses and boundaries matter |
| Failed scripts | 3 rejected by Lean, 2 refused by the audit | as registered | a rejection says nothing about truth: FS-C01 states a true theorem |
| Axioms | 99 theorems, 170 constants | `propext`, `Classical.choice`, `Quot.sound` | no `sorry`, no added axiom |
| Kernel replay | `leanchecker` on both proof modules | PASS | Lean's kernel again |
| Export replay | OxiLean and Nanoda on 17,483 records (proofs) and 17,602 (refutations) | agree on every record; 0 unsupported, 0 rejected | two other kernels, one shared export |
| Definition reuse | closure digests of the five 001B definitions in the accepted `Challenge.lean`, `ChallengeC.lean` and the proof export; Lake manifest revisions | identical | no competing definitions |
| Statement correspondence | 57 statement-closure digests from `ChallengeC.lean`; SDK ENV-VERIFY, ENV-DEFINITIONS | equal; VERIFIED_PASS, CORRESPONDS | the kernel accepted exactly the registered statements |
| Source fidelity | reading, [`CORRESPONDENCE.md`](CORRESPONDENCE.md) | Author reading accepted; frozen RV CLAIMED_PASS | author import and reconciliation passed; human correspondence |
| Stochastic model, Kalman–Bucy optimality | none | NOT_RUN | |
| External audit items | [separate register](EXTERNAL_AUDIT_ROUND_2.md) | NOT_RUN in this replay | audit received, not independently replayed |
| Physical correspondence | none | NOT ESTABLISHED | |

## Negative controls

| Change | Control | Witness |
|---|---|---|
| ∂𝒱/∂q: denominator without 2; +4 for −4; sign flipped | NC-C01–03 | ν = q = 1 |
| ∂𝒱/∂ν: q(2 − q); Task 14 form without its 4 | NC-C04, 05 | ν = q = 1 |
| Root 2/(1 + √ν); (√(1 + ν) − 1)/ν | NC-C06, 07 | ν = 9/16; ν = 3 |
| Envelope 1 − q⋆; q⋆²; bound q⋆ < 1/2 | NC-C08–10 | ν = 3 |
| Direction swapped; no turning point; ν-threshold 1 | NC-C11–13 | ν = 1; q = 3/2 |
| q ≥ 0 removed: uniqueness; minimum | NC-C14, 15 | ν = 3, q = −2; ν = 1, q = −4 |
| ν = 0; ν = −1 † | NC-C16, 17 | q = 5; 0/0 |
| Σ = 0 †; λ < 0 | NC-C18, 19 | λ = Π = 1; λ = −1, Σ = 4, Π = 1 |
| Riccati root with √(λ² + ΣΠ) | NC-C20 | λ = 1, Σ = 24, Π = 1 |
| q = 0 stationary; strict minimum at G⋆ | NC-C21, 22 | slope −ν/2; G = G⋆ |

† depends on Lean's a/0 = 0. Failed scripts: FS-C01 (true envelope identity, `ring` fails), FS-C02 (false envelope, type mismatch), FS-C03 (uniqueness without q ≥ 0, positivity fails); audit refusals AX-C01 (`sorry`), AX-C02 (new axiom).

## RLT SDK and RLT-RV

| Interface | Outcome |
|---|---|
| RLT SDK workspace `RLT-KF-001C` (accepted SDK 0.1.0.dev3, kernel `06763c72`) | 7 of 7 obligations satisfied, two of them controls: the proof of 𝒱⋆ = q⋆ is refused for 𝒱⋆ = 1 − q⋆, and an admitted proof is refused by the axiom policy |
| Package replay | REPRODUCED |
| RLT-RV matrix | KC-R01 to R08 VERIFIED_PASS; KC-R09 (source reading) CLAIMED_PASS; optional KC-R10 (stochastic model, Kalman–Bucy) and KC-R11 (external audit) UNRESOLVED. Overall **INCOMPLETE**, as registered and as for 001A/B |
| RLT kernel | UNSUPPORTED for these statements: it checks natural-number arithmetic |

Freeze manifest of the recorded run: `cc95804a8950b067264a40460d911f9b536c4b4e9360c2ed7e1434ea5e6a020e`; an exploratory developer run before it gave `c7d7c6ce…`. Manifests cover run records and differ between runs; the package (about 1.8 GB with materials) stays out of git, and `scripts/reproduce.py` rebuilds it. Recorded run: 26 of 26 steps PASS, workspace 891 s, RV 199 s.

## Newly derived, beyond the printed text

KF-CD1g/CD2g (derivatives wherever νq + 2 ≠ 0), KF-CS6/CS7 (sign of each partial), KF-CS8 (no joint stationary point), KF-CB2 (𝒱⋆ < 1), the uniqueness half of KF-CK1, KF-CK7x (minimality over every stationary gain λ + G > 0, added after registration and disclosed there), and the closed-interval form of Lemma 3.6.

## Found along the way

1. **"One positive root" and the negative root.** For ν > 0, ∂𝒱/∂q also vanishes at q = −2/(√(1 + ν) − 1), where 𝒱 is defined (NC-C14). The printed sentence is exact; uniqueness of the stationary point needs q ≥ 0, i.e. A4 (author question 2).
2. **RLT-RV failed closed on restated definitions.** The first RV run left KC-R03 to KC-R08 BLOCKED: every statement whose closure reached a 001C definition had a different digest from the challenge, although the definitions were textually identical. Cause: Lean abstracts the `OfNat 2` side proofs into auxiliary constants named after the first declaration in the module that needs them. ChallengeC restated the 001B definitions, so its `qStar` referred to `RLT.KF001.variance._proof_1`; the proof module imports 001B, so its `qStar` referred to `RLT.KF001C.dVdq._proof_2`. The SDK correctly treated these as different records. Fix, which is also the stated requirement: ChallengeC now imports the accepted 001B module instead of restating it; all 57 statement digests then agree. Worth a sentence in RLT-RV's documentation: statement correspondence is structural, auxiliary names included.
3. **Task 14 coverage.** Part G checks the derivative and q⋆ identities on positive symbols; it has no row for uniqueness, minimality, monotonicity or limits. The thesis cites T8.1 for Lemma 3.6, which 001C did not rerun.

## Limits

- `ChallengeC.lean` is extracted from the statement lines of the proof file. The statement check therefore establishes what the kernel accepted; that it matches the thesis is the reading in `CORRESPONDENCE.md`, written by the party that wrote the proofs (Claude), and has now been confirmed by the author in the recipient-relayed reading.
- The SDK registration's expected outcomes follow 001A/B and were not changed after any run. An exploratory RV run on the first challenge export was BLOCKED (finding 2), and a workspace run started on it was stopped before completion; after the fix the exports, statement digests and registration were regenerated. Both exploratory runs and the recorded run were made in the same session.
- All engines read one export from one exporter; Mathlib came from its public cache.
- The developer run reused SDK, OxiLean and Nanoda builds made in the same session from the pinned sources; their binary digests differ from the VPS install of 001A/B (`backend-sha256.txt` there), which establishes neither identity nor difference of behaviour.
- The clean clone was taken from the local repository on the machine of development.

## For the VPS acceptance gate

One command. It assumes git, uv, elan and the 001A/B backend install; the three paths default to that install's python and OxiLean locations (from `../rlt-kf-001/evidence/vps-acceptance/backend-sha256.txt`) and must be overridden by exporting the variables if they moved. The Nanoda harness has no default there, so set `RLT_SDK_NANODA_PERDECL` first. It runs in a subshell, so a failure does not close the terminal.

```sh
( set -eu; export RLT_SDK_PYTHON="${RLT_SDK_PYTHON:-$HOME/.local/share/rlt-sdk-dev3/venv/bin/python}" RLT_SDK_OXILEAN_VERIFY="${RLT_SDK_OXILEAN_VERIFY:-$HOME/.local/share/rlt-backends/oxilean/oxilean-verify}" RLT_SDK_NANODA_PERDECL="${RLT_SDK_NANODA_PERDECL:?export the path of the pinned rlt-oxi-nanoda-perdecl}"; for f in "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL"; do test -x "$f" || { echo "missing backend: $f"; exit 2; }; done; W=$(mktemp -d "$HOME/kf001c-acceptance.XXXXXX"); cd "$W"; git clone -q --branch rlt-kf-001c https://github.com/thinkthoughts/Bounded-Failure-Window src; git -C src checkout --detach b76bd4f1fdbb69728a0cde52720f0dd143ff89ef; git -C src rev-parse HEAD > source-commit.txt; date -u > timestamp-utc.txt; uname -a > environment.txt; "$RLT_SDK_PYTHON" -m rlt_sdk --version >> environment.txt 2>&1 || true; sha256sum "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL" > backend-sha256.txt; python3 src/rlt-kf-001c/scripts/reproduce.py "$W/run" 2>&1 | tee run.log; echo "source $(cat source-commit.txt); evidence in $W" )
```

Acceptance: `source-commit.txt` names the pinned replay revision `b76bd4f1fdbb69728a0cde52720f0dd143ff89ef`; checkout that revision before running the reproduction script. the last line of `run.log` is `REPRODUCTION PASS (scope full, …)` with 26 steps PASS; `run/summary.json`, `run/logs/` and the four text files are retained as the sealed evidence.

## Author review and external audit follow-up

All eight readings are accepted; the original computational evidence remains sealed. [Reconciliation helper](scripts/reconcile_author_reading.py) imports the separate KC-R09 reading using the existing VPS exports. The current machine matrix remains INCOMPLETE; the human PASS must not be promoted to VERIFIED_PASS. The new audit targets the original thesis at `99ff3d16`, not the 001C branch. The agreed next tasks are tau (§6.2), then Lemma 7.6a; proposed v1.2 assistance is recorded in the external audit register.

## AI disclosure

Claude (Anthropic) wrote the original registration, Lean files, scripts, register and report, and ran the developer commands at the direction of Dan Hawkley. Dan operated the independent VPS replay; ChatGPT prepared the author-reading record, separate audit register and reconciliation procedure.

## Published author reconciliation

[Sealed reconciliation evidence](evidence/author-reconciliation/).

Manifest SHA-256:
`9fdfe1be816d4f39669f49c085061a5cb7f577cd741180734be98d59aa821fac`.

KC-R09 contains both author and implementer PASS readings.
Its consolidated status remains CLAIMED_PASS.
The overall machine verdict remains INCOMPLETE.

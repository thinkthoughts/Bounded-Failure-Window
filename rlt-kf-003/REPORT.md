# RLT-KF-003 report: Lemma 7.6a

23 December 2026. Implementer: Claude, for Dan Hawkley. Source commit of the recorded run: `89be11ad5d4b17fe51409fb045e474d93a852b68`. Registration commit, before any proof: `ede5726a6968166d07fb11604837849684c44497`.

## Result

**Lemma 7.6a holds as printed, and the version that Theorem 7.6 uses holds too.** Both are proved in Lean on Mathlib's conditional expectation, from the three standard axioms. The printed lemma stops one step short of its use: it speaks of Y′, and Theorem 7.6 needs Y_θ₁. Equality of the joint laws supplies the step.

| Claim | Status |
|---|---|
| **Literal**: the printed display, about Y′ | PROVED; its law hypothesis is idle |
| **Intended**: the same inequality for Y_θ₁, on its own probability space | PROVED from the printed hypotheses |
| **Corrected candidate**: the display plus "equal joint laws give equal errors" | PROVED; the wording is a proposal to the author |
| Causal version at each t (Theorem 7.2's inequality, for a target f(s)) | PROVED, for Y′ and for Y_θ₁ |
| **Theorem 7.6** | **unverified**: one arrow of its proof and (i) ⇒ (iv) are established |

The correspondence gate passed: the repository PDF has the MD5 and size that Zenodo lists for v1.1, and each claim has one reading. John Holder accepted all eleven [author questions](AUTHOR_QUESTIONS.md); see the [recipient-relayed author reading](AUTHOR_READING.md). Dan Hawkley's independent VPS acceptance has passed all 20 registered engine-scope stages.

## Answers to the seven questions

1. **Relationship.** s – Y_θ₂ – Y′ is a Markov chain: the garbled observation carries information on s only through Y_θ₂.
2. **Independence.** U independent of the *pair* (s, Y_θ₂) gives 𝔼[Z | Y_θ₂, U] = 𝔼[Z | Y_θ₂]. Independence from each separately is too weak (NC-G01). Conditional independence of s and Y′ given Y_θ₂ is already enough for the inequality.
3. **Projection.** 𝔼[Z | m] is the orthogonal projection onto the m-measurable subspace of L², and the unique minimiser of the mean-square error, up to null sets.
4. **Inequality.** For m₁ ⊆ m₂ the gap is exactly 𝔼[(𝔼[Z | m₂] − 𝔼[Z | m₁])²].
5. **Joint law.** It has a single role: replacing Y′ by Y_θ₁. Equal marginal laws, and equal joint laws at each single time, are too weak (NC-G04, NC-G05).
6. **Causal against whole-path.** A causal garbling is a whole-path garbling. A whole-path garbling can violate the inequality at a fixed time (NC-G09).
7. **Contribution to Theorem 7.6.** The arrow "garbling ⇒ ordered smoothing errors for every f(s) ∈ L²". The smoothing-error formula, the localisation in frequency, the spectral conclusion and (ii) ⇒ (iii) stay open.

## Findings for the author

- **Printed gap** (above). The proof of Theorem 7.2 contains the missing sentence.
- **(i) ⇒ (ii) in Theorem 7.6** already follows from the preceding steps (i) ⇒ (iv) ⇒ (ii). The closing paragraph with t → ∞ and Lévy's theorem is a second proof.
- **Register**: title and status of 7.6a differ between the PDF's Appendix A and the repository.
- **White components** need a stated meaning of Y_θ(u ≤ t) in the causal definition.

The external audit report was unavailable to the implementer. Holder subsequently confirmed that the printed gap is precisely audit item F-01, without an additional discrepancy.

## Verification

Clean clone of `89be11a`, scope `--engines`: **20 of 20 steps PASS** ([`evidence/run-89be11a`](evidence/run-89be11a)).

| Check | Outcome |
|---|---|
| Lean 4.37.0, Mathlib `b19a33db` | builds; 142 constants, 76 theorems audited, only `propext`, `Classical.choice`, `Quot.sound`; `leanchecker` passes |
| Registered statements | 21, for 20 rows |
| Controls in Lean | 10 false statements refuted; 1 strict instance (1/4 > 0) |
| Scripts that must fail | 5 of 5 fail for the registered reason |
| Independent program, exact rationals | 1,120 enumerated garblings, 400 pseudo-random causal garblings at three times, 400 channels, every control, 264 Gaussian comparisons: PASS |
| OxiLean 0.1.7 | proofs 38,953 records, controls 35,579: all verified |
| Nanoda (pinned) | proofs 40,820, controls 37,367: all verified; it agrees with OxiLean on every common record |
| Statement correspondence (OxiLean) | 21 of 21 identical to the challenge; the reversed inequality refused; the admitted file refused for `sorryAx` |

Finite checks support the statements; the proofs establish them. All three checkers read exports or terms from one Lean elaboration, and OxiLean and Nanoda read the same export files.

## Open or incomplete

- **RLT SDK workspace and RLT-RV: no completed run.** The exports are about 240 MB, and RLT's reader needs about 6 GB for one; the workspace holds two. The workspace trial on this 8 GB machine was killed for lack of memory: no verdict. RLT-RV was not started. The engine replay above is a direct run of the same executables with the SDK adapters' arguments, and is labelled so.
- **RLT statement digests**: the challenge export matches its register in the clean run. For the proof export, one development comparison on the same bytes found all 21 target digests equal; the step was killed in the clean run of `ce1ceb0` and in two retries, so it carries no sealed result.
- **Two earlier clean runs** are recorded in `evidence/failed-runs/`: `99acee9` (step 09 failed: a control was rejected for an unregistered reason; I then stopped the run) and `ce1ceb0` (the digest step above: INCONCLUSIVE).
- **Premises, unverified**: that any studied sweep satisfies the garbling hypotheses; every Gaussian, spectral, filtering or physical statement.
- The matched-variance remark (possible 002B) is untouched. Every earlier file on the branch is unchanged (step 01).

## Independent VPS acceptance

One command, 15 to 40 minutes, about 15 GB of disk and 6 GB of free memory: more than 002 needed. The backend paths default to those of the 002 acceptance.

```sh
( set -euo pipefail; export RLT_SDK_PYTHON="${RLT_SDK_PYTHON:-$HOME/.local/share/rlt-sdk-dev3/venv/bin/python}" RLT_SDK_OXILEAN_VERIFY="${RLT_SDK_OXILEAN_VERIFY:-$HOME/.local/share/rlt-backends/oxilean/oxilean-verify}" RLT_SDK_NANODA_PERDECL="${RLT_SDK_NANODA_PERDECL:-$HOME/rlt-sdk-003-acceptance.Oedt2K/nanoda-pinned/rlt-oxi-nanoda-perdecl}"; for f in "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL"; do test -x "$f" || { echo "missing backend: $f"; exit 2; }; done; W=$(mktemp -d "$HOME/kf003-acceptance.XXXXXX"); cd "$W"; git clone -q --branch rlt-kf-003 https://github.com/thinkthoughts/Bounded-Failure-Window src; git -C src -c advice.detachedHead=false checkout -q --detach 89be11ad5d4b17fe51409fb045e474d93a852b68; git -C src rev-parse HEAD > source-commit.txt; date -u > timestamp-utc.txt; { uname -a; free -g; } > environment.txt; sha256sum "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL" > backend-sha256.txt; rc=0; python3 src/rlt-kf-003/scripts/reproduce.py "$W/run" --engines 2>&1 | tee run.log || rc=$?; find source-commit.txt timestamp-utc.txt environment.txt backend-sha256.txt run.log run/summary.json run/backends.json run/engine-replay.json run/logs -type f 2>/dev/null | sort | xargs sha256sum > SHA256SUMS || true; echo "exit $rc; source $(cat source-commit.txt); evidence in $W"; exit $rc )
```

Accept when the last `REPRODUCTION` line reads `REPRODUCTION PASS (scope engines, commit 89be11ad5d4b, 0 local changes)` with 20 steps PASS and the closing line begins `exit 0`. On a machine with 14 GB available, leave out `--engines` to add the SDK workspace and RLT-RV. The acceptance publication added this report and `evidence/`; subsequent commits record author correspondence separately.

## Published independent VPS acceptance

Clean source: `89be11ad5d4b17fe51409fb045e474d93a852b68`.

Engine scope: 20/20 PASS, zero local changes, exit 0.

[Sealed VPS evidence](evidence/vps-acceptance/).

Manifest SHA-256:
`992a3b77826e31b97f11a6af83208cc5711e142b707621f638604e1b9741c5af`.

Full RLT SDK workspace and RLT-RV reconciliation remain outstanding.
All eleven author readings have been accepted; no machine reconciliation is claimed. Theorem 7.6 remains unverified.

## Author response and revised research order

Holder confirmed the intended Y_θ₁ inequality, the joint-independence wording, raw filtration and integrated observation convention, and accepted the Markov remark. He prefers a buildup using Y′ followed by the final displayed Y_θ₁ result, and retaining the Lévy paragraph as an alternative proof. His intended future register title is “Two-sided ordering”, status proved, linked to the RLT record. No manuscript change is made here.

Next: return to the 001 stochastic-relay derivation (Proposition 3.1, KF-R09), then the remaining Gaussian/spectral steps of Theorem 7.6. Full SDK/RV integration is deferred by agreement; Holder offered to help using his backend-equipped laptop. The 002B remark remains separate. See [AUTHOR_READING.md](AUTHOR_READING.md). These decisions do not change the sealed proof inventory or the independent 20-stage engine replay.

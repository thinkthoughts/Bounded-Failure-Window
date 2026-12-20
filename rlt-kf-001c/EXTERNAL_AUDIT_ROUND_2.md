# External audit round 2 — received 20 December 2026

This register summarizes the separate thesis/repository audit supplied by John Holder, not an RLT verification result. It does not audit the 001C formalization branch, and it does not replace the earlier scoped review of 001A/B receipts.

- Target: original thesis repository at `99ff3d16c88d8a65b24cc32129a87c2230d97be3`, including the v1.1 PDF and historical v1.0.
- Received archive: `reviewer-audit-bounded-failure-window-2026-12-20.zip`.
- SHA-256: `527257c4b109c5fa0d5b8428b924c87aeddf62b9866045064cd2fef0ce27a7a0`.
- Intake checks: ZIP integrity passed; report, six scripts, six parseable JSON evidence files. RLT has not executed the scripts or independently established their claims. The attachment is retained privately; the digest identifies the received bytes, not a signature.

## Reviewer-reported outcomes

83 registered results reviewed (75 marked proved, one to-verify, four numerical, two definitions, one conjecture); zero false numbered results reported under the intended hypotheses; one incorrect unnumbered prose claim in §6.3. 26 findings: six major, eleven moderate, nine minor/editorial; none categorized theorem-breaking. The reviewer reports mathematical validation of Lemma 7.6a with a printed-expression discrepancy. This is not a Lean verification or RLT acceptance result. Numerical reproduction required external platform shims.

## Proposed RLT assistance for a future v1.2 revision

| Audit ID | Reported issue | Proposed RLT work |
|---|---|---|
| F-01, F-08 | Lemma 7.6a proof/register discrepancy; filtration assumptions | Register exact PDF/source statements, resolve author reading, formalize only the agreed mathematical scope; register stochastic assumptions separately. |
| F-02 | Theorem 3.4 proof and domain/standing assumptions | Register intended hypotheses, construct proof/negative controls and check relation to accepted Normal Form. The gain issue reinforces our earlier finding. |
| F-03, F-12, F-14 | Manuscript, register and PDF synchronization | Compare pinned authoritative sources and build correspondence checks. Clarify which source produced each PDF version with John. |
| F-04 | Task 19 mixed precision and misleading diagnostic; reviewer reports 45/45 cases resolved | Reproduce the original discrepancy from a clean pin, preregister precision and tolerance tests, compare a candidate fix and seal evidence. |
| F-05 | Nonfinite limit handling and missed narrow extrema | Build adversarial exact/high-precision test cases, distinguish analytical and numerical guarantees, check classifier implementation and regression results. |
| F-06, F-16–18 | Parser, stale artifacts, ledger and portability | Register minimal failing fixtures and deterministic replay checks; coordinate changes with upstream. |
| F-07, F-09, F-26 | §6.3 prose direction, proposed H2 discharge, alternative proof | Check the exact readings and proof obligations; consider separate mathematical follow-up after agreed sequence. |

Other findings concern editorial, citation, metadata, release and provenance matters; upstream author ownership is preserved. No changes to the original thesis, accepted 001A/B or 001C proofs, preregistration, or sealed evidence are proposed here. Do not prune research branches in response to fork/remote observations.

Disposition: received, structurally checked, reviewer findings recorded, individual RLT verification not yet run. John and RLT already agreed tau (§6.2) then Lemma 7.6a. Potential v1.2 assistance is an invitation for discussion, not a commitment to resolve all findings. The earlier verification-mirror audit remains separately registered at https://rlt-fro.now/RLT-KF-001/external-audit/.

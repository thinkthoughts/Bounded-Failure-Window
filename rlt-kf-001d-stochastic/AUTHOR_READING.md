# RLT-KF-001D-R1 — author reading (recipient-relayed)

John Holder supplied written answers to all ten questions through Dan Hawkley. The following is a recipient-relayed summary, not an authenticated signature or a machine verification. It refers to [the unchanged questions](AUTHOR_QUESTIONS.md) at documentation baseline `09b01a48917a8a2ac513d0ae6fe16b7762494e3c` (blob `6c0b77e1c3322c401a9d78ef4326a4434d60fcdc`), and the registered model M1–M7 in [MODEL_CORRESPONDENCE.md](MODEL_CORRESPONDENCE.md).

| Question | Author reading |
|---|---|
| 1 | Accepted: hidden OU, integrated observation and constant-gain relay equations as registered. |
| 2 | Accepted: with x = ŝ − s the process term has a minus sign; −W is Brownian and the variance is unchanged. Author plans a clarifying half-sentence in v1.2. |
| 3 | Accepted: the driving noises are independent as processes, the intended layout; author plans to state independence explicitly in v1.2. He identifies this as the same gap flagged by the December audit from the correlation side. |
| 4 | Accepted: the initial pair is independent of both noises jointly; the two initial values may depend on each other. |
| 5 | Accepted: Chapter 3 concerns the variance of the unique invariant one-time marginal law. Possible joint-law work in Theorem 7.6 is separate. |
| 6 | Accepted: parameter and constant-gain/stability reading as registered. |
| 7 | Accepted: the integrated noise intensity is variance per unit interval length; consistent with the 003 integrated-observation reading. |
| 8 | Accepted: the stated limiting results; specifically retain G²/Π → 0 alongside G → 0 for the low-precision floor limit. |
| 9 | Accepted: KF-R09 is proved for the stated model under M1–M7; keep original sealed 001 matrices unchanged pending RLT-RV reconciliation. |
| 10 | Accepted scope boundary: time-varying gains and coloured noise are outside the printed Theorem 7.6. Kalman–Bucy optimality is used only as the existing Proposition 3.5 premise, not re-proved or generalized. |

**Disposition:** all ten author readings accepted. No new mathematics or computational replay is claimed here. Independent engine scope remains 25/25 PASS, with 58/58 published hashes verified; source `09b70521d095ba5209a862dad1d1571f3184f81c`, evidence publication `835c0b337d1aea51b33b380bcdbadb93bf812fff`. Full SDK workspace, RLT statement digests and RLT-RV remain NOT_RUN/deferred. The original KF-R09 matrix remains UNRESOLVED pending reconciliation. Thesis main and existing evidence are unchanged.

**Application-side report (author-reported, not independently reproduced by RLT):** Holder reports successful classification of the published filters he has tested in his application repository wherever the problem admits the 1D OU form; he explicitly does not claim all filters. This is a candidate for future empirical correspondence, not a theorem or physical validation.

**Next agreed mathematical work:** Theorem 7.6, starting from the accepted 003 lemma and 001D model. Register remaining Gaussian/spectral obligations and any premises separately; defer SDK/RV integration until the mathematical work is completed.

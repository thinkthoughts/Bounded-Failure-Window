# 003 — author reading (recipient-relayed)

John Holder's response, relayed by Dan Hawkley on 24 December 2026. This is a summary of correspondence, not a direct author submission, signature, or machine semantic check.

Reviewed publication: `f6ca29910156c514ed5bf6a27d051edfe26b7f4f`. Independent engine replay pin: `89be11ad5d4b17fe51409fb045e474d93a852b68`. Registered source: v1.1 PDF at `99ff3d16c88d8a65b24cc32129a87c2230d97be3`; [eleven questions](AUTHOR_QUESTIONS.md).

| Question | Author-confirmed reading / decision |
|---|---|
| 1. Intended conclusion | The inequality about Y_θ₁ is intended; the Y′ in the printed display is an oversight. Both versions have been proved. |
| 2. External audit | Holder confirms the discrepancy is precisely F-01, not a separate finding. |
| 3. Corrected wording | For v1.2, show the Y′ inequality first, then transfer via joint law and display Y_θ₁ as the final conclusion. The original PDF remains unchanged. |
| 4. Same target | Z = f(s); on the other probability space the same function f is applied to its signal. |
| 5. Joint independence | U is independent of the pair (s, Y_θ₂) jointly. Holder wants this explicit wording in the definition and lemma, with the exact counterexample cited in a footnote. |
| 6. Filtration | Raw σ-field as written, without completion or right-continuity. |
| 7. White components | Integrated observation is intended; restore a sentence stating this in the next revision. |
| 8. Alternative proof | Keep the Lévy paragraph as an alternative proof of (i) ⇒ (ii); label the main chain (i) ⇒ (iv) ⇒ (ii). The paragraph also explains the causal-to-whole-path error transition. |
| 9. Register | Title "Two-sided ordering", status proved, pointing to the RLT repository as the record. These are the author's intended upstream register edits, not changes made here. |
| 10. Scope and research order | Agrees with the formalized scope. Return to 001, specifically KF-R09 (Proposition 3.1 as a statement about the stochastic relay), to derive it from the ground up before completing Theorem 7.6. Defer SDK/RV integration until the end; Holder offered help using his own backend-equipped laptop. |
| 11. Markov remark | Author welcomes the short Markov/conditional-independence remark beside Blackwell discussion. |

All eleven questions answered; correspondence accepted within the registered 003 scope. 003 independent engine replay is complete (20/20), but full SDK/RLT-RV has not completed and the author reading has not been imported into RLT-RV. No upgrade to machine verification is implied. Theorem 7.6 as a whole remains unverified, along with its Gaussian and spectral premises.

## Revised research order

1. **Return to KF-R09**, the optional unresolved stochastic relay requirement in 001A/B. Register and derive Proposition 3.1 with explicit model assumptions; do not retroactively alter any sealed 001 evidence.
2. **Theorem 7.6** — register its remaining Gaussian and spectral steps separately; derive them from explicitly established foundations.
3. **Full SDK/RV integration** — deferred by agreement, with the author offering practical help. Independent evidence, author correspondence and machine reconciliation remain distinct.
4. The 002B matched-variance Gaussian remark and broader v1.2 engineering proposals remain separately registered, with no implementation commitment.

The future v1.2 text and result register remain under Holder's authority. No upstream manuscript or register has been modified.

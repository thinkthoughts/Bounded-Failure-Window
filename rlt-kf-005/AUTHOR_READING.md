# RLT-KF-005 — Author reading addendum

Received from John Holder, relayed by Dan Hawkley, December 29, 2026. All twelve questions answered. This is a recipient-relayed transcription, not a cryptographically authenticated author signature or RV reconciliation. Frozen proof and acceptance evidence remain unchanged.

## Author response

1. Agree. h is a finite signed measure and h ∗ Y₂ is the mean-square integral. Yes, name the class in v1.2.

2. Agree. Beyond that class, "h = δ" means the operator is the identity. Worth stating.

3. Yes, and more than a half-sentence. A wording change like that needs the reasoning shown. It might be worth breaking into two sentences.

4. Drop "causal" from the hypotheses. State it for linear time-invariant h, with one line tying it back to Definition 7.1.

5. Agree with the reading, and say it in print. Independent of the pair (s, y_θ₂), the two parts doing separate work, s alone failing. It is the same "jointly" point as the Lemma 7.6a round, now showing up in 7.5(2).

6. Yes, state it. n stationary Gaussian with density S_θ₁ − S_θ₂ is a conclusion, and saying so takes a hypothesis out of the statement.

7. Agree. S_s > 0 almost everywhere, as in Theorem 7.6. The argument is local and H is free outside the signal band.

8. Yes, of interest for v1.2. Worth stating.

9. Agree. "Realises θ₁" means equality of the joint process laws of (s, Y′) and (s, y_θ₁). The law of Y′ alone is too little, as your h = −δ, n = 0 case shows.

10. Yes, print it. For S_s > 0, a garbling by convolution plus independent noise exists exactly when S_θ₁ ≥ S_θ₂ almost everywhere. It is a clean way to put it.

11. Agree with one revision. "General linear filters" is too vague, and the status should be explicit (at least until the rest of chapter is done), because it won't be until we explore all the branches that we make the final filter statement. I would put it this way: "Proposition 7.5(2): proved for impulse responses that are finite signed measures. For a filter given only by its transfer function, the argument gives H = 1 almost everywhere, that is, the operator is the identity."

12. On Corollary 7.3, there is no operator-class reading to fix beforehand, because 7.3 uses no filter class at all. It rests on Definition 7.1, Theorem 7.2, continuity of P and Theorem 2.4, and Definition 7.1 allows any causal garbling, linear or not. So the class rules from 1 and 2 do not apply to it, and neither does S_s > 0. The independence and joint-law point is already in print in Definition 7.1. And causality is essential in 7.3, as Counterexample 7.12 shows, so the drop in 4 does not carry over.

What I would pin down for 7.3 instead:

(1) Is C2′ a hypothesis? The statement says "continuous (and satisfies C2′)", but the proof uses only continuity. A continuous non-increasing P already has an open initial segment as its superlevel set, plateaus or not. Can C2′ go, or is it there only to match the Chapter 2 classes?

(2) The endpoint of the domain. "Empty, the whole domain or (θ₋, x)" assumes an open domain. If a sweep's domain includes its left end, the lower ray is [θ₋, x).

(3) Cyclostationary sweeps. P(θ) is written without t. For sampled observations (§7.5), Theorem 7.2 holds pointwise in t, so the corollary should say which metric it is applied to.

One confirmation: the printed 7.5(2) matches what this round found, "S_s > 0" without a.e., "h causal", and "n independent" without saying of what. So the v1.2 changes from 4, 5 and 7 all stand.

John

## Status

Independent engine acceptance 24/24; evidence publication 5044eb3a2e40a22ced63bf74598361061cd99271. Full SDK/RV remains deferred. The next mathematical study is Corollary 7.3; the SDK/RV decision is non-blocking per RLT direction, not a new author agreement.

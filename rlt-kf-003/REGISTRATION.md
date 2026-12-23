# RLT-KF-003 registration: Lemma 7.6a and the conditional-expectation step of the information ordering

Registered **before** any RLT-KF-003 proof or check was written. Later changes are listed at the end with their reason; nothing above that list is edited after the first commit of this file.

- Authoritative source: **the published v1.1 PDF**, `thesis/Holder_2026_Shape_Classification_of_Failure-Sets.pdf` at `99ff3d16c88d8a65b24cc32129a87c2230d97be3`, SHA-256 `d5e9e884c262df1fe6f7f6ed5604887b41f1b1acd0bcbc9805520dac31ca45ea`, MD5 `c20e110573047ecbb64b8d0bf6c2f659`, 1,496,856 bytes, 92 pages. The MD5 and size are those Zenodo lists for `Final-1.1.pdf` of record 23755886 (doi:10.5281/zenodo.23755886), read on 23 December 2026.
- Secondary source: `thesis/Thesis_Draft_full.md`, SHA-256 `f8d0b94a632b3b91ac04579d925b1409abcb694772fdf63b95ce0cabc52111d1`. It has no Lemma 7.6a.
- Documentation baseline: `fb53e7c0a341c19e9a718b2013a1443e26978c8a` (accepted 002 with author reconciliation). Nothing at that commit is modified.
- Machine-checked pointers: [`sources/sources.json`](sources/sources.json), `sources/check_sources.py`.
- Out of this stage by instruction: the matched-variance remark (`rlt-kf-002/MATCHED_VARIANCE_REMARK.md`, possible 002B).

## 1. The printed statement

PDF pages 55–56 (printed pages 45–46), section 7.2. Transcribed from the rendered page and compared with the text layer:

> **Lemma 7.6a (two-sided ordering).** Suppose Y′ is measurable with respect to σ(Y_θ₂) ∨ σ(U), with U independent of (s, Y_θ₂), and (s, Y′) has the law of (s, Y_θ₁). Then, for every square-integrable Z measurable with respect to s,
>
> 𝔼[(Z − 𝔼[Z | Y′])²] ≥ 𝔼[(Z − 𝔼[Z | Y_θ₂])²]
>
> *Proof.* σ(Y′) ⊆ σ(Y_θ₂) ∨ σ(U). Conditioning on the larger σ-field cannot increase the mean-square error. Because U is independent of (s, Y_θ₂), E[Z | Y_θ₂, U] = E[Z | Y_θ₂]. The left side is therefore at least the right side. □
>
> The same argument, applied at each t with the causal σ-fields, gives the causal version used in the proof of Theorem 7.2.

The published v1.0 PDF (SHA-256 `3484684841e0bc089f4396b47c98cd5f46826cffbe0a3f17a0576c42e58cfcec`, at `94371a3e`) prints the same lemma and proof on the same pages.

Related passages: Definition 7.1 and Theorem 7.2 (PDF p. 54), Theorem 7.6 with proof (p. 56), status note (p. 58: "its argument has not been reviewed independently"), open item (p. 65), Appendix A (p. 74).

## 2. Discrepancies found by reading

| ID | Finding |
|---|---|
| DX-1 | **Printed expression against hypothesis and use.** The lemma assumes that (s, Y′) has the law of (s, Y_θ₁), but its display is about Y′, and Y_θ₁ does not occur in the conclusion. The proof never uses equality in law. The proof of Theorem 7.6 cites the lemma for "the smoothing error of Z given **Y_θ₁** is at least that given Y_θ₂". The step from Y′ to Y_θ₁ is missing from the lemma and its proof. The proof of Theorem 7.2 states that step ("Equality of joint laws gives P(θ₁) = …"). |
| DX-2 | **Register.** The PDF's Appendix A has "Two-sided ordering (step (iv) ⇒ (ii) of Theorem 7.6)", status "proved; not independently checked". The repository register has "Whole-path garbling (step (iv) ⇒ (ii) of Theorem 7.6)", status `to-verify`. |
| DX-3 | **Draft.** The Markdown argues (iv) ⇒ (ii) in one sentence of the proof of Theorem 7.6 and has no lemma. |

The external audit (F-01, F-08) reports "a printed-expression discrepancy", a "proof/register discrepancy" and "filtration assumptions". The audit report is retained privately and was not available here. DX-1 to DX-3 come from this reading of the PDF; that DX-1 is the auditor's item is **an assumption, put to the author**.

## 3. Three claims, kept apart

| Claim | Text | Status before proof |
|---|---|---|
| **L (literal)** | the printed lemma, display about Y′, on the probability space that carries s, Y_θ₂, U, Y′ | well-formed; to be proved exactly as printed, law hypothesis included |
| **I (intended)** | under the same hypotheses, the error given Y_θ₁ is at least the error given Y_θ₂, as Theorem 7.6 uses it | reading of the use on p. 56, not of the display |
| **C (corrected candidate)** | L together with 𝔼[(Z₁ − 𝔼[Z₁ \| Y_θ₁])²] = 𝔼[(Z − 𝔼[Z \| Y′])²], where Z = f(s), Z₁ = f(s₁) for one measurable f and (s₁, Y_θ₁) may live on another space; hence I | **a proposal of this stage**; the thesis text is not altered |

**Correspondence gate: passed.** The authoritative source is available and identified by digest. L has one reading. I and C differ from L by one named step, and each is stated separately, so no choice between them is needed before formalization. What remains for the author is wording and confirmation (`AUTHOR_QUESTIONS.md`).

## 4. Definitions (Lean namespace `RLT.KF003`)

| ID | Meaning | Lean |
|---|---|---|
| GD-mse | 𝔼[(Z − 𝔼[Z \| m])²] for a σ-field m | `mse μ m Z := ∫ ω, (Z ω - (μ[Z\|m]) ω) ^ 2 ∂μ` |
| GD-σ | σ(X) for a random element X | `sig X := MeasurableSpace.comap X inferInstance` |
| GD-field | σ(Y_u : u ∈ A) for a family of observations and an index set A | `obsField Y A := ⨆ u ∈ A, sig (Y u)` |
| GD-path | the whole family as one random element | `path Y ω u := Y u ω` |
| GD-gar | the garbling hypotheses of Lemma 7.6a | `Garbling μ s Y₂ U Y'`: s, Y₂, U, Y′ measurable; U independent of (s, Y₂); σ(Y′) ≤ σ(Y₂) ⊔ σ(U) |
| GD-cgar | Definition 7.1 without its equality in law | `CausalGarbling μ s Y₂ U Y'`: the same for paths, with σ(Y′_u : u ≤ t) ≤ σ(Y₂,u : u ≤ t) ⊔ σ(U) for every t |

σ(Y(≤ t)) is `obsField Y (Set.Iic t)`; σ(Y(ℝ)) is `obsField Y Set.univ`, equal to `sig (path Y)`. The whole-path results take an arbitrary measurable observation space, so an observation with a white component is covered when it is given as a random element. For the causal results the index is any preorder, and the family must be a family of random elements; an observation with a white component enters through an integrated or tested version. Which version the thesis means is put to the author.

## 5. Hypotheses and premises

| ID | Item | Kind |
|---|---|---|
| H-P | μ is a probability measure; s, Y_θ₂, U, Y′, Y_θ₁ are random elements (measurable) | implicit in print |
| H-ind | U independent of the **pair** (s, Y_θ₂) | printed |
| H-meas | Y′ measurable for σ(Y_θ₂) ∨ σ(U); per t in the causal version | printed |
| H-law | (s, Y′) and (s, Y_θ₁) have one **joint** law | printed |
| H-Z | Z = f(s) with f measurable, Z square-integrable. For real Z this is "measurable with respect to σ(s)" (Doob–Dynkin); both forms are stated | printed |
| PM-1 | that a studied sweep satisfies the garbling hypotheses (Propositions 7.5, 7.7) | **model premise, unverified** |
| PM-2 | s Ornstein–Uhlenbeck, η_θ stationary Gaussian, independent of s, spectral densities | **model premise, unverified**; not used by any target |
| PM-3 | the smoothing-error formula, the approximate identity, the monotone map and the spectral conclusion in Theorem 7.6 | **unverified** |

No error inequality appears as a hypothesis of any target. No target mentions a Gaussian law: Lemma 7.6a does not need one.

Totalization: in Lean the conditional expectation of a non-integrable function is 0 and the integral of a non-integrable function is 0. Square-integrability is assumed in every target on `mse`, so neither convention is used.

## 6. Targets

**T** printed; **D** derived here.

| ID | Item | Statement | Src |
|---|---|---|---|
| GL-P1 | 3 | for Z ∈ L² and an m-measurable W ∈ L²: 𝔼[(Z − 𝔼[Z\|m]) W] = 0 | D |
| GL-P2 | 3 | 𝔼[(Z − W)²] = mse(m, Z) + 𝔼[(𝔼[Z\|m] − W)²] | D |
| GL-P3 | 3 | mse(m, Z) ≤ 𝔼[(Z − W)²], with equality iff W = 𝔼[Z\|m] a.e. | D |
| GL-P4 | 3 | the L² class of 𝔼[Z\|m] is the orthogonal projection of the class of Z onto the closed subspace of m-measurable classes | D |
| GL-M1 | 4 | for m₁ ≤ m₂: mse(m₁, Z) = mse(m₂, Z) + 𝔼[(𝔼[Z\|m₂] − 𝔼[Z\|m₁])²] | D |
| GL-M2 | 4 | for m₁ ≤ m₂: mse(m₂, Z) ≤ mse(m₁, Z) | T ("conditioning on the larger σ-field …") |
| GL-I1 | 2 | σ-fields: if mU is independent of mS ⊔ mY and Z is mS-measurable and integrable, then 𝔼[Z \| mY ⊔ mU] = 𝔼[Z \| mY] a.e. | T |
| GL-I2 | 2 | the same for Z = f(s), Y₂, U | T |
| GL-C1 | 1, 2 | H-ind implies that s and U are conditionally independent given Y₂ | D |
| GL-C2 | 1, 2 | Markov form: if s and Y′ are conditionally independent given Y₂, then mse(σ(Y₂), f(s)) ≤ mse(σ(Y′), f(s)), without U | D |
| GL-L1 | 4 | **claim L**, as printed, with Z measurable for σ(s) and the unused H-law among the hypotheses | T |
| GL-L2 | 4, 5 | claim L without H-law: the hypothesis is idle for the printed display | D |
| GL-L3 | 5 | equal joint laws of (s, Y′) and (s₁, Y₁) give equal errors, on possibly different spaces | T (proof of 7.2) |
| GL-L4 | 5 | **claim C/I**: error given Y_θ₁ ≥ error given Y_θ₂ | T (as used) / D (as a lemma) |
| GL-L5 | 5 | claim L when Y′ is only almost everywhere equal to a garbling | D |
| GL-T1 | 6 | causal version at each t, for Y′ | T |
| GL-T2 | 6, 7 | causal version at each t, transferred to Y_θ₁ (the inequality of Theorem 7.2, target f(s)) | T |
| GL-T3 | 6, 7 | a causal garbling is a whole-path garbling ((i) ⇒ (iv) at the level of the definitions) | T |
| GL-T4 | 7 | a causal garbling gives the two-sided inequality for Y_θ₁ directly, with no limit t → ∞ | D |
| GL-T5 | 6 | `obsField Y univ = sig (path Y)` | D |

"Item" refers to the numbered questions of the request. GL-C1 and GL-C2 use Mathlib's conditional independence, which assumes a standard Borel sample space; this assumption is confined to those two rows.

## 7. Contribution to Theorem 7.6, fixed in advance

Lemma 7.6a supplies one arrow: whole-path garbling ⇒ for every f with f(s) ∈ L², smoothing error given Y_θ₁ ≥ smoothing error given Y_θ₂ (claim I). A pass here establishes that arrow and (i) ⇒ (iv). It leaves open: the smoothing-error formula ∫|ĝ|² S_sS_θ/(S_s + S_θ), its localisation in frequency, the passage to S_θ₁ ≥ S_θ₂, and (ii) ⇒ (iii). **Theorem 7.6 stays unverified by RLT whatever the outcome.**

## 8. Controls, registered before the proofs

Negative controls: false statements, each to be refuted in Lean on a finite probability space, and recomputed exactly by the independent program. Bits are fair and independent unless stated.

| ID | Kind | Altered statement | Witness (error given Y′ or Y₁; error given Y₂) |
|---|---|---|---|
| NC-G01 | independence | H-ind weakened to "U ⟂ s and U ⟂ Y₂" separately | s = a ⊕ b, Y₂ = a, U = b, Y′ = Y₂ ⊕ U = s: 0 against 1/4 |
| NC-G02 | independence | 𝔼[Z \| Y₂, U] = 𝔼[Z \| Y₂] under the same weakening | the same |
| NC-G03 | measurability | H-meas dropped | Y₂, U constant, Y′ = s: 0 against 1/4 |
| NC-G04 | law | joint law replaced by equal marginal laws of s and of the observation | Y₁ = s; Y₂ = Y′ an independent bit: 0 against 1/4 |
| NC-G05 | law | joint law of (s, path) replaced by the joint law of (s, Y(t)) at each single t | Y₁ = (a, a ⊕ s); Y′ = Y₂ two bits independent of s: 0 against 1/4 |
| NC-G06 | direction | ≤ in place of ≥ | Y₂ = s, Y′ constant: 1/4 against 0 |
| NC-G07 | strictness | > in place of ≥ | Y′ = Y₂ |
| NC-G08 | target | Z not measurable with respect to s | Z = U, Y′ = U, Y₂ constant: 0 against 1/4 |
| NC-G09 | causality | a whole-path garbling gives the causal inequality at each t | times 0, 1; Y₂ = (0, s), Y′ = (s, 0): at t = 0, 0 against 1/4 |
| NC-G10 | projection | GL-P3 for W not m-measurable | m trivial, W = Z: 0 against 1/4 |

Positive controls:

| ID | Content |
|---|---|
| PC-G1 | Lean: a garbling with strict inequality: Y₂ = s, Y′ = U: 1/4 > 0. The hypotheses are satisfiable and the inequality is not always an equality |
| PC-G2 | exact computation: binary symmetric channels. Y₂ = s ⊕ N, Y′ = Y₂ ⊕ U, N and U Bernoulli(1/4): error 3/16 given Y₂, 15/64 given Y′; the direct channel with crossover 3/8 on its own space gives 15/64 |
| PC-G3 | exact computation: jointly Gaussian vectors with rational covariances, first-order autoregressive signal, observations with added independent noise: causal and two-sided errors ordered |

Scripts that must fail (`controls/`): FS01 a true target with a failing script; FS02 the direction control NC-G06 as a theorem; FS03 GL-L2 with its independence hypothesis removed; AX01 `sorry`; AX02 a new axiom. A rejected script says nothing about truth.

## 9. Verification plan

1. Lean 4.37.0 at the pinned Mathlib `b19a33db`; axiom audit of every declared constant (only `propext`, `Classical.choice`, `Quot.sound`); `leanchecker`.
2. Independent program: Python standard library only, exact rational arithmetic, no import of thesis or RLT code. Conditional expectation by averaging over the blocks of the partition a finite observation generates. It checks the identities and the inequality on enumerated and pseudo-random finite spaces, every control of section 8, and PC-G2, PC-G3.
3. Statement correspondence: admitted one-page challenge file, statement digests, a wrong challenge that must be refused.
4. Exports replayed by OxiLean and Nanoda through the accepted 002 configuration (RLT SDK 0.1.0.dev3 at rlt-rv `e3d413b8`, kernel `06763c72`, OxiLean 0.1.7 `906967a9`, Nanoda `7aa17cf6` pinned).
5. Outcomes kept apart: PASS, FAIL, TIMEOUT, KILLED, NOT_RUN; for engines also unsupported against rejected. An unsupported record is reported as unsupported.
6. Stop at Dan Hawkley's independent VPS acceptance and John Holder's reading.

## Changes after registration

No target, hypothesis, claim or control was added, removed or weakened.

1. **Binder names and carriers (section 9, items 3 and 4).** RLT's statement digest covers binder names. Anonymous instance arguments get names that contain the module name, so proof and challenge digests differed although the statements were the same terms. Instance arguments and one binder of `obsField` are now named, and the 21 statements are exported once more as definitions (`Carrier.*`) before any proof, so that proof terms cannot rename their binders. A carrier proves nothing. The compared exports also open with the definitions and library constants of the statements, as in 002.
2. **NC-G05 in Lean** uses one bit repeated (Y′(0) = Y′(1) = b) for "two bits independent of s", which keeps the witness on the two-bit space. The independent program checks this form and the registered three-bit form.
3. **Independent program**: three rows beyond section 9, item 2: an enumeration of all triples of bit functions on two fair bits (joint against separate independence); a pair of Gaussian noises with equal variance that no ordering relates, as an illustration; a wrong conditional expectation that the program must detect.
4. **Engine replay (section 9, items 3 and 4).** The exports have about 240 MB, three times those of 002, because the closure of the conditional expectation contains Mathlib's L² theory. RLT's reader needs about 6 GB for one of them and the SDK workspace holds two. In the first trial, on an 8 GB machine, the workspace step was **killed for lack of memory: no verdict**. The replay is therefore registered as a direct run of both engines, with the arguments of the SDK adapters, over every record (`rlt/engine_replay.py`), with OxiLean's statement comparison and RLT's statement digests. The SDK workspace and RLT-RV steps keep their registration and expected outcomes as a separate scope for a machine with 14 GB available.
5. **FS03 (section 8).** The first script was rejected because it named a lemma that Mathlib lacks, and the control runner missed the error format, so step 09 of the clean run of `99acee9` failed (`evidence/failed-runs/`). The script now offers the independence of U from s alone where independence of the pair is required, and must be rejected for that reason.
6. **RLT digests of the proof export.** In the clean run of `ce1ceb0` every other step passed and this one was killed for lack of memory (RLT's reader peaks near 6 GB on `solution.ndjson`): overall INCONCLUSIVE, log in `evidence/failed-runs/`. The step moves to the full scope. In the `--engines` scope the correspondence of proof and challenge rests on OxiLean's structural comparison of all 21 statements and 32,686 supporting declarations.

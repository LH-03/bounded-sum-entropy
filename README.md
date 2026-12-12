# Maximum Shannon entropy for bounded integer sums with many summands

[Read the paper (PDF)](paper.pdf) · [Markdown](paper.md) · [Word](paper.docx) · [LaTeX](paper.tex) · [中文导读](supplement/reading-guide-zh.md) · [Lean 4](formal/README.md) · [Verification](verification/README.md) · [BibTeX](CITATION.bib)

Anonymous research manuscript for review · Version 1.2 · 12 December 2026

Three people independently choose numbers from 0 to 3. You see only their sum. If each person chooses uniformly, twelve different triples give 4, while only one gives 0. Is there a better way to keep the sum unpredictable?

![The output entropy is 2.984 bits for three uniform inputs, 1.811 bits for three fair endpoint inputs and 3.196 bits when a single input fills in the gaps.](figures/three-summands.png)

The best strategy in this example uses two fair choices between 0 and 3. The third person chooses from all four symbols, with probabilities approximately $(0.1914,0.3086,0.3086,0.1914)$. That person determines the residue of the sum modulo 3. The others supply randomness within each residue class. [Section 1](paper.md) derives these numbers, and [Supplement F.1](supplement/finite-and-continuous.md) certifies optimality for this example.

[Kovačević's conjecture](https://arxiv.org/abs/2008.01138) asks whether this division of roles works for every number $n$ of independent inputs and every integer alphabet $\{0,\ldots,r\}$. Let $h_d$ be the entropy of a fair binomial count with $d$ trials, in nats, and put $Z_{n,r}=e^{h_n}+(r-1)e^{h_{n-1}}$.

## Main results

| Statement | Range | Where |
|---|---|---|
| The maximum Shannon entropy is exactly $\log Z_{n,r}$. All maximizing inputs are identified up to permutation. | $n\ge C r^8$ for an absolute constant $C$ | [Theorem 1.1](paper.md#theorem-1-1) |
| The gap above $\log Z_{n,r}$ is $O(n^{-41/40})$. Systems reaching the candidate value satisfy three quantitative stability estimates. | All $n,r\ge2$, uniformly in the alphabet size | [Theorem 1.2](paper.md#theorem-1-2) |
| The minimum probability that two independent copies of the sum agree is determined exactly, with all equality cases. | All $n,r\ge2$ without a symmetry restriction | [Theorem 1.3](paper.md#theorem-1-3) |

**The unrestricted Shannon conjecture remains open in this work.** For example, with three users choosing from 0 to 6 the maximum lies between 4.14173 and 4.16503 bits. The main exactness theorem gives a sufficient growth condition, with no practical threshold claimed.

## Where to start

- **Why the most direct proof fails.** Example 1 beats the candidate in a single residue class. [Proposition 2.5](paper.md#proposition-2-5) constructs higher-entropy output laws that pass every convex comparison with the fair count but cannot arise from independent inputs.
- **How the Shannon proof works.** [Proposition 3.3](paper.md#proposition-3-3) identifies the sharp average conditional variance for uniform residues. Section 4 counts crossings on a grid. The table in Section 5.2 explains why exactly two rows determine the sign of the entropy change.
- **What stability says about exact zeros.** [Proposition 6.4](paper.md#proposition-6-4) shows that for large $n$ at most two users can give positive probability to every symbol, uniformly in $r$. Lemma 6.3 and Appendix B quantify the entropy lost when neighboring output intervals overlap.
- **The shorter route to collisions.** Read Lemma 2.2, [Proposition 2.4](paper.md#proposition-2-4) and Section 7. [Proposition 7.1](paper.md#proposition-7-1) shows why independent repetition can be improved with two uses, even with optimal one-use output marginals.
- **Few inputs and fine alphabets.** [Proposition 8.1](paper.md#proposition-8-1) bounds the three-input gap by 0.0375 bits. [Proposition 8.2](paper.md#proposition-8-2) gives a discrete test for the continuous conjecture. [Proposition 8.3](paper.md#proposition-8-3) gives exact continuous entropy bounds for three and four inputs with a uniform fractional part.

## Companion materials

| File | Contents |
|---|---|
| [Finite certificates and the continuous problem](supplement/finite-and-continuous.md) | F.1–F.5 cover four finite cases, the six-symbol cutoff, changing the grid and the exact three- and four-input Shannon maximum under uniform total residues. |
| [Boundary models](supplement/boundary-models.md) | B.1–B.3 distinguish rare interior choices from small inward displacements and give a sufficient condition on just one input law. |
| [Rényi entropy and collisions](supplement/renyi-and-collisions.md) | Positive orders under symmetry, symmetric sums of pairs, an interval around order two for fixed $n,r$, and an optimized two-use example. |
| [中文导读](supplement/reading-guide-zh.md) | 从三个独立报数的人讲起，说明怎样补齐余数，为什么恰好两行留下损失，以及完整猜想还缺哪一步。 |
| [中文补充证明](supplement/further-proofs-zh.md) | 均匀余数与条件方差、固定一人的充分条件、全支撑人数上界的另一条证明。 |

## Verification and scope

The [Lean project](formal/README.md) contains proofs of the formal statements corresponding to Theorems 1.1–1.3. The mathematical exposition also includes propositions with their own analytic proofs. The Lean coverage claim is limited to the three main theorems. The [verification guide](verification/README.md) separates illustrative Python calculations from exhaustive C++ certificates. The three main theorems do not rely on a finite search.

The paper describes the use of AI in the mathematical work, formalization and exposition. It is an anonymous manuscript for review. Readers can compare the formal definitions and quantifiers directly with the paper and reproduce the axiom audit. No independent peer review is claimed.

To compile the LaTeX source, keep [the three figures](figures/) next to `paper.tex` in their `figures/` directory. From the repository root run `tectonic paper.tex` or compile twice with a standard LaTeX installation. The Markdown article uses the same relative image paths.

## Citation

Anonymous. *Maximum Shannon entropy for bounded integer sums with many summands*. Research manuscript for review, version 1.2, 12 December 2026. [BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff)

For a particular result, include its identifier, for example “Theorem 1.1” or “Supplement F, Proposition F.5”. The main theorem numbers are unchanged from [v1.1](https://github.com/LH-03/bounded-sum-entropy/tree/v1.1), which includes the formalization. [v1.0](https://github.com/LH-03/bounded-sum-entropy/tree/v1.0) preserves the initial analytic manuscript. Version 1.2 expands the proofs and examples, brings selected supplementary results into the article and adds the Chinese reading guide.

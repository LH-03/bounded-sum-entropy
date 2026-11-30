# Maximum Shannon entropy for bounded integer sums with many summands

[Manuscript (PDF)](paper.pdf) · [Word (.docx)](paper.docx) · [LaTeX](paper.tex) · [Markdown](paper.md) · [Lean formalization](formal/README.md) · [BibTeX](CITATION.bib) · [Verification guide](verification/README.md)

Anonymous manuscript for review, version 1.1, 30 November 2026. Each user independently selects an integer from zero to $r$. The receiver observes their sum. The manuscript studies which input distributions maximize its entropy and which minimize the probability of seeing the same sum twice.

| Result | Scope | Citation in version 1.1 |
|---|---|---|
| Kovačević's Shannon entropy conjecture holds exactly, with all equality cases | $n\ge C r^8$ for an absolute constant $C$ | [Theorem 1.1](paper.md#theorem-1-1) |
| The difference between the optimum and the conjecture is $O(n^{-41/40})$, with quantitative control of the input laws | Every alphabet, including $r$ growing arbitrarily with $n$ | [Theorem 1.2](paper.md#theorem-1-2) |
| Exact minimum collision probability and unique input configuration up to permutation | All $n,r\ge2$ | [Theorem 1.3](paper.md#theorem-1-3) |

The unrestricted Shannon conjecture is open in this work. For example, the results leave the case of three independent users choosing freely from seven symbols unresolved. The three main theorems have analytic proofs and corresponding Lean 4 formal proofs in [the formalization project](formal/README.md), including reproducible build and axiom-audit instructions. The computational certificates concern additional finite problems. The manuscript records the role of AI models (GPT-6.2 Astra for the core manuscript and computational materials; GPT-6.2 Sol and Gemini 4 Neon for the Lean 4 formalization) and has not received independent peer review. Formal compilation and manuscript-to-Lean statement equivalence should be independently reproduced and checked.

## Companion materials

| File | Contents |
|---|---|
| [Finite certificates and the continuous problem](supplement/finite-and-continuous.md) | Four unrestricted finite instances, a three-user entropy gap below 0.0375 bits, and an equivalence between the continuous conjecture and finite short alphabets |
| [Rare interior symbols and a common inward step](supplement/boundary-models.md) | An alphabet-independent local theorem and a certified three-user family with a common step, including the analytic proofs needed by the verifier |
| [Rényi entropy and two channel uses](supplement/renyi-and-collisions.md) | Positive Rényi orders under symmetry, symmetric pairs, a two-use improvement over independent repetition, and a counterexample to Shannon monotonicity under reflection |
| [Additional structural proofs, in Chinese](supplement/further-proofs-zh.md) | Sharp uniform-residue statements, a sufficient condition on one input law, and bounds on the number of full-support users |
| [Lean 4 formalization](formal/README.md) | Formal proofs of Theorems 1.1–1.3, module map, pinned toolchain and reproducible axiom-audit commands |
| [Reproducible calculations](verification/README.md) | Standard-library Python checks, standalone C++ verifiers, compilation options and reference run sizes |

## Citing this manuscript

Anonymous. *Maximum Shannon entropy for bounded integer sums with many summands*. Research manuscript, version 1.1, 30 November 2026. A theorem or proposition number identifies the precise statement, for example “Theorem 1.1” in the paper or “Proposition B.2” in the common-step supplement. The repository tag for this release is **v1.1** (**v1.0** is preserved as the initial analytic-proof snapshot prior to the Lean 4 formalization). The [BibTeX entry](CITATION.bib) records its status as an unpublished manuscript. The [citation metadata](CITATION.cff) provides the same preferred reference for repository tools.

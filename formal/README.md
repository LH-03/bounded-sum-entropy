# Lean formalization

This directory contains the Lean 4 formalization accompanying
[Maximum Shannon entropy for bounded integer sums with many summands](../paper.md).
The formalization includes declarations and proofs for all three main theorems,
together with their supporting finite-probability, entropy, reflection, and Fourier arguments.

Version 1.2 reorganizes the manuscript. The declarations for Theorems 1.1–1.3
and their Lean proofs are unchanged from version 1.1. The correspondence is
at the level of the mathematical statements. For example, Section 7.1 of
the paper now gives a direct autocorrelation calculation for reflection.
The full-support argument in Section 6.5, Appendix B and the additional
propositions are separate analytic arguments. The audit below does not
certify every intermediate assertion in this expanded exposition.

## Reproduce the verification

The project pins Lean **4.34.0** in `lean-toolchain` and its mathlib dependencies in
`lake-manifest.json`. Install [Elan](https://github.com/leanprover/elan), then run from
this `formal/` directory:

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true AxiomAudit.lean
```

The Lake configuration sets `warningAsError = true`, so warnings are treated as
build failures. A clean full build of the project modules takes several minutes
on the largest analytic files (`PerturbedBinomialScore`, `ExactShannon`, and
`UniformShannon`). The final command prints the transitive axiom dependencies of
36 selected declarations, including all three main theorems. Inspect its actual
output when independently reproducing the audit.

## Main theorem coverage

| Manuscript result | Formal declaration | Coverage |
| --- | --- | --- |
| [Theorem 1.1](../paper.md#theorem-1-1): eventual exactness and uniqueness | `BoundedSumEntropy.theorem_1_1` in [`ExactShannon.lean`](BoundedSumEntropy/ExactShannon.lean) | For `n ≥ C r^8`, proves the maximum Shannon entropy is `log Z_{n,r}` on the full input simplex and characterizes **all** equality cases, up to permutation. |
| [Theorem 1.2](../paper.md#theorem-1-2): uniform approximation and stability | `BoundedSumEntropy.theorem_1_2` in [`UniformShannon.lean`](BoundedSumEntropy/UniformShannon.lean) | Proves the uniform `O(n^{-41/40})` gap and asymptotic expansion, and all three stability estimates in equation (4). Its `wasserstein1` is defined by the infimum of transport costs over finite couplings. |
| [Theorem 1.3](../paper.md#theorem-1-3): minimum collision probability | `BoundedSumEntropy.theorem_1_3` in [`Collision.lean`](BoundedSumEntropy/Collision.lean) | Proves the sharp collision minimum, attainment, and the necessary and sufficient equality classification on the full input simplex for all `n,r ≥ 2`. |

## Supporting modules

The library comprises 53 modules under `BoundedSumEntropy/`, all transitively
imported by [`BoundedSumEntropy.lean`](BoundedSumEntropy.lean). Key entry
modules by manuscript section:

- **Probability model and candidate:** `Independent.lean` defines the independent integer sum and product simplex; `ShannonCandidate.lean` proves the proposed input distribution is valid and attains `log Z_{n,r}`.
- **Entropy and rounding (Section 2):** `VarianceDecomposition.lean`, `EntropyBudget.lean`, `ShannonNormalizer.lean`, `RoundingVariance.lean`, and `ResidueLoss.lean`.
- **Localization (Sections 3–4):** `ReflectionSecondDerivative.lean`, `ConditionalVarianceDeviation.lean`, `SingleInputLocalization.lean`, `UniformResidueBound.lean`, and `ImprovedEstimates.lean`.
- **Eventual exactness (Section 5):** `ComparisonModel.lean`, `PerturbedBinomialScore.lean`, and `ExactShannon.lean`.
- **Uniform stability (Section 6):** `LowFrequencyReflection.lean`, `FourierSmoothing.lean`, `UniformVarianceLower.lean`, and `UniformShannon.lean`.
- **Collision probability (Section 7):** `CollisionReflection.lean`, `CollisionOrbits.lean`, `CollisionCandidate.lean`, `FactorRecovery.lean`, and `Collision.lean`.

The top-level [`BoundedSumEntropy.lean`](BoundedSumEntropy.lean) imports the main
proof modules. [`AxiomAudit.lean`](AxiomAudit.lean) checks the theorem
dependencies using `#print axioms`. Use the commands above to reproduce the build and audit. Each declaration
can also be inspected directly. The expected axiom set is the standard
`propext`, `Classical.choice`, and `Quot.sound`, with no project-specific axioms.

## Scope of verification

Lean checks the *formal statements actually written in the project*. Before
citing the manuscript as formally verified, independently compare the Lean
definitions, quantified hypotheses, conclusions, and equality cases against the
English statements in `paper.md`. Successful compilation does not on its own
establish novelty, significance, or independent peer review. The Lean 4
formalization was completed with GPT-6.2 Sol and Gemini 4 Neon.

The supplementary finite-case C++ certificates and Python calculations have
a separate [verification guide](../verification/README.md).

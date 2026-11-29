# Lean formalization

The project uses Lean 4.34.0 and the mathlib revision recorded in `lake-manifest.json`. With [Elan](https://github.com/leanprover/elan) installed, run these commands from `formal/`.

```sh
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

| Manuscript result | Lean coverage |
| --- | --- |
| Theorem 1.1, eventual exactness | The probability model, existence of the maximum, and the exact candidate construction are proved. The eventual upper bound and its equality classification are open in Lean. |
| Theorem 1.2, uniform approximation and stability | The lower bound in (3) is proved. The uniform upper bound, equivalent asymptotic expansion, and the three estimates in (4) are open in Lean. |
| Theorem 1.3, minimum collision probability | `BoundedSumEntropy.theorem_1_3` proves the exact minimum, attainment, and both directions of the equality classification on the full probability simplex. |

`Independent.lean` supplies the finite product law by summing tuple probabilities over each ordinary integer sum. It proves that this law is exactly the coefficient vector of the corresponding polynomial product and that the independent-copy collision probability is its squared Euclidean norm. The collision proof uses coefficientwise reflection averaging, a sharp weighted-sign tail bound, a finite half-grid perturbation at integer atoms, and recovery of the inputs from a root of the output polynomial. `ShannonCandidate.lean` proves that the candidate of (2) is a probability law and realizes exactly `log Z`.

`VarianceDecomposition.lean` proves (6). `ShannonNormalizer.lean` combines the Gaussian conditional entropy bound with the fair-binomial score expansion to prove the normalized budget (7) with an explicit absolute constant. It also proves the alphabet-uniform expansion of the candidate `log Z`, with an error of order `n⁻²`. `RoundingVariance.lean` proves (10). `ResidueLoss.lean` proves the partition bound (11) and its single-input localization consequence with explicit absolute constants.

The commands in `AxiomAudit.lean` print the transitive dependencies of the main proved declarations. Each listed declaration uses only `propext`, `Classical.choice`, and `Quot.sound`.

The auxiliary results now include finite Efron-Stein and Gram bounds, endpoint localization, residue Fourier and moment estimates, and complex analytic characteristic-function bounds. These are supporting results; the outstanding parts of Theorems 1.1 and 1.2 remain open.

# Verifying the calculations

The three main theorems have analytic proofs and corresponding formal statements proved in [Lean 4](../formal/README.md). They do not use either C++ search. The checks below have two different roles.

- The Python programs reproduce examples and test identities on explicit families.
- The C++ programs cover continuous regions of probability space by subdivision. A proof combines the certified inequalities with the analytic cases in the supplements. The first verifier concerns F.1. The second concerns the one-step templates of B.2.

Run the commands below from this directory. The Python checks require Python 3.10 or later and its standard library. The shell examples for C++ assume GCC or Clang on a system supporting 128-bit integers. On Windows, a current x64 MSVC Developer Command Prompt also works. For MSVC use /O2 /EHsc /fp:precise, select /std:c++17 or /std:c++20, and write preprocessor defines as /DNAME=value.

## Algebraic checks

~~~sh
python check_paper.py
python check_examples.py
~~~

[check_paper.py](check_paper.py) checks 48 uniform-residue variance examples, the fair single-input replacement identity for 528 choices of $r,y$, and 186,368 boundary-path comparisons, including spans not divisible by the step.

[check_examples.py](check_examples.py) works through the new examples and related finite comparisons.

| Where | What is checked |
|---|---|
| Figure 1 and Example 1 | Output masses by convolution, conditional probabilities and the displayed entropies in bits |
| Proposition 2.5 and Section 8.3 | The three-site change that preserves rounding and the five-site change that preserves moments through order three |
| Appendix B | Inclusion probabilities, consecutive count ratios and the bound on entry probabilities for 161 biased-coin systems |
| Section 7 and Supplement R | The exact fractions $15/128$, $14263/1048576$ and $6266879/462422016$, and the opposite effects of reflection on Shannon and order-two entropy |
| Section 8.1 and F.2 | The seven-symbol interval and the six-symbol numerical cutoff |
| B.3 | All 928 rational endpoint inequalities used in the finite part of (B7) |

For example the three entropies in Figure 1 are 2.984266, 1.811278 and 3.196353 bits to six places. Entropy values, noninteger Rényi scores and decimal displays use floating point. The perturbation identities, collision examples, sign of the Shannon change in Example 2, and the finite part of (B7) use integers or rational arithmetic. The programs also retain the checks on binomial boundary comparisons and symmetric orbits.

The figures are illustrative. Figure 1 comes from the three convolutions above. Figure 2 uses the convolution of four uniform densities in Section 6.3. Figure 3 enumerates the five consecutive outputs at each of four fixed levels in Appendix B.

## F.1. The unrestricted finite verifier

[Proposition F.1 and its terminal face proof](../supplement/finite-and-continuous.md) · [C++17 source](certify_finite.cpp)

~~~sh
c++ -O3 -std=c++17 -DADDER_SENDERS=3 -DADDER_SPAN=3 certify_finite.cpp -o check33
./check33
~~~

Compile a separate executable for each pair in the table by changing the two defines. The optional first argument sets the maximum number of tree nodes. A successful complete run prints PASS and exits with status zero. A node-budget or dyadic-resolution failure prints INCOMPLETE and does not certify the case. The proof uses the analytic face result, and the six-symbol run also uses the cutoff proved after (F1).

| Users | Span | Lower entropy numerator, denominator $2^{24}$ | Nodes | Depth |
|---:|---:|---:|---:|---:|
| 3 | 3 | 37,170,108 | 275,585 | 60 |
| 3 | 4 | 41,682,020 | 22,791,959 | 92 |
| 3 | 5 | 45,234,123 | 16,119,795 | 126 |
| 4 | 3 | 40,388,716 | 56,979,747 | 87 |

All four cases were recompiled and run to completion for version 1.2 with x64 MSVC, C++17, /O2, /EHsc and /fp:precise. All returned PASS with the numerators, node counts and depths above, a total of 96,167,086 nodes. The counts are reference values because floating-point proposals may change the size of a correct tree.

A PASS covers the search for the specified pair only. The analytic argument on faces with at most two unrestricted users, the derivative restriction and the moment cutoff are explained in [F.1–F.2](../supplement/finite-and-continuous.md). The case $(3,6)$ is outside this table.

## B.2. The common-step verifier

[Proposition B.2 and the analytic leaves](../supplement/boundary-models.md) · [C++20 source](certify_endpoint_steps.cpp)

~~~sh
c++ -O2 -std=c++20 -DMICRO_SPAN=13 -DMICRO_SHORT=0 certify_endpoint_steps.cpp -o full13
./full13 2000000 30
c++ -O2 -std=c++20 -DMICRO_SPAN=13 -DMICRO_SHORT=1 certify_endpoint_steps.cpp -o short13
./short13 2000000 30
~~~

The arguments set the node budget and the number of proposal iterations. The representative trees at span 13 verify all the numerical templates needed for the arbitrary-step transfer. The analytic leaf and the extension to biased choices of endpoint group are justified in the supplement.

| Span | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Short tree nodes | 787 | 789 | 803 | 833 | 859 | 875 | 877 | 991 | 881 | 1019 | 997 |
| Full tree nodes | F.1 | F.1 | F.1 | 1,499 | 1,517 | 1,495 | 1,499 | 1,549 | 1,531 | 1,537 | 1,553 |

All 19 numerical entries were recompiled and rerun for version 1.2 with x64 MSVC, C++20, /O2, /EHsc and /fp:precise. Each used the arguments shown above and returned PASS. To reproduce the other spans, change MICRO_SPAN while keeping MICRO_SHORT equal to 1 for a short tree or 0 for a full tree. The three full entries marked F.1 use the first verifier.

Full span 13 had 601 integer-certificate leaves, 7 analytic leaves and 169 order exclusions after 776 splits. Short span 13 had 390, 15 and 94 leaves of those kinds after 498 splits. Acceptance checks use outward rounding and integer comparisons. The MSVC 128-bit type in the source is provided by recent MSVC standard libraries. All intermediate binaries can be built outside this repository.

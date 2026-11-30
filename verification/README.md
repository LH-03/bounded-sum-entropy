# Verifying the calculations

The main paper's three theorems are proved analytically and verified in [Lean 4](../formal/README.md). The Python programs exercise identities and examples. The two C++ programs certify whole regions of continuous probability space for the supplementary finite theorems. Their analytic terminal cases are part of the proofs.

Run the commands below from this directory. The Python checks require Python 3.10 or later and its standard library. The shell examples for C++ assume GCC or Clang on a system supporting 128-bit integers. On Windows, a current x64 MSVC Developer Command Prompt also works. For MSVC use /O2 /EHsc /fp:precise, select /std:c++17 or /std:c++20, and write preprocessor defines as /DNAME=value.

## Algebraic checks

~~~sh
python check_paper.py
python check_examples.py
~~~

The first program checks 48 uniform-residue variance examples, the fair single-input replacement identity for 528 choices of $r,y$, and 186,368 boundary-path comparisons, including spans indivisible by the step. The second reproduces $15/128$, the two-use example $14263/1048576$, the strict decrease of Shannon entropy under reflection, and finite checks on symmetric input orbits. Its direct entropy-score checks at noninteger Rényi orders use floating point. The exact claims have the analytic and integer arguments in the accompanying text.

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

These are complete runs recorded during the investigation. The packaged source was recompiled for the $(3,3)$ case when preparing version 1.0. The other three larger runs in this table are the previously completed runs of the same source. Their counts are reference values, because choices of floating-point proposals can change the size of a correct tree.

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

In the version 1.0 rerun of the two representative trees, full span 13 had 601 integer-certificate leaves, 7 analytic leaves and 169 order exclusions after 776 splits. Short span 13 had 390, 15 and 94 leaves of those kinds after 498 splits. The other entries are completed runs from the investigation. Acceptance checks use outward rounding and integer comparisons. The MSVC 128-bit type in the source is provided by recent MSVC standard libraries. All intermediate binaries can be built outside this repository.

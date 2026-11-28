# Finite certificates and the continuous problem

Anonymous companion to *Maximum Shannon entropy for bounded integer sums with many summands*, version 1.0, 28 November 2026. Labels in this file have prefix F. The notation $M_{n,r},h_d,A_d,Z_{n,r}$ is defined in Section 1 of [the manuscript](../paper.md). Entropies are in nats unless bits are specified.

## F.1. Four unrestricted finite cases

**Proposition F.1.** $M_{n,r}=\log Z_{n,r}$ with the unique input configuration (2), up to permutation, for $(n,r)=(3,3),(3,4),(3,5),(4,3)$.

| $n$ | $r$ | Maximum in bits, rounded | Cells in a completed run | Maximum depth |
|---:|---:|---:|---:|---:|
| 3 | 3 | 3.196352874279 | 275,585 | 60 |
| 3 | 4 | 3.584338649772 | 22,791,959 | 92 |
| 3 | 5 | 3.889788837229 | 16,119,795 | 126 |
| 4 | 3 | 3.473127015780 | 56,979,747 | 87 |

The search covers products of full simplexes, including all real probabilities. Its analytic terminal case is a face on which at most two users can use interior symbols. Consider the sum of these two inputs conditional on its residue. At a nonzero residue its quotient is a single coin. At residue zero its quotient has polynomial proportional to $a+bz+cz^2$, with $b\ge2\sqrt{ac}$ from the two cross products of the endpoint masses. The normalized polynomial factors into at most two Bernoulli polynomials, allowing deterministic coins and taking limits on boundary faces. Adding the remaining endpoint coins gives conditional entropies at most $h_{d_j}$. Optimizing residue masses gives the claimed bound. Equality forces the fair-binomial output in every row and the semicircle root argument of Section 7 of the manuscript identifies its factors. This face bound also follows from Theorem 2.3 of Kovačević's original paper. [Original paper](https://arxiv.org/abs/2008.01138)

The following facts justify the other leaves of the computation.

1. By permutation order users by increasing interior mass. A simultaneous reflection lets the first user satisfy $p_0\ge p_r$. The initial simplex for that user replaces the vertex $e_r$ by $(e_0+e_r)/2$. A cell inconsistent with the ordering can be discarded.
2. For a product of simplexes, convolution at any point is a convex combination of the convolutions at all tuples of vertices. For a positive reference law $q$, a strict upper bound on $-\sum p\log q$ at every vertex bounds the whole cell. Compare against the achieved entropy of fair endpoint users and a rational distinguished law. Its unnormalized weights are $6204$ per endpoint and $10000$ per interior point for three users, or $5821$ and $10000$ for four users.
3. Let $l_s,u_s$ be the minimum and maximum vertex output probability at $s$. When all $l_s>0$, transferring mass in the $i$th input from $j$ to $k$ increases entropy at rate $\sum_s p_{-i}(s)[\log p(s+j)-\log p(s+k)]$. Use $\log l_{s+j}-\log u_{s+k}$ and minimize over the other users' vertices. A strictly positive result implies that a global maximizer in the cell must have $p_i(j)=0$. The intersection with this face consists of the convex hull of precisely the original vertices with that coordinate zero. An empty intersection excludes the cell.
4. Remaining cells are bisected through the midpoint of an edge. Each split covers its entire parent. In the six-symbol case an additional exact moment exclusion is used, proved below.

All decisions that certify leaves use integer enclosures. The separator proposal can use floating point. Logarithms in fixed units of $2^{-24}$ are bounded by range reduction, the odd-power expansion of $2\operatorname{atanh}z$ through degree 31 on $0\le z\le1/3$, and the inequalities $x/(1+x)\le\log(1+x)\le x$. The omitted odd-power tail is smaller than one fixed unit. The vertex denominators are $2^{16}$ and $2^{14}$ for three and four users, respectively. Products, logarithm bounds and outward rounding are implemented in the [C++17 verifier](../verification/certify_finite.cpp). Reproduction commands and the scope of each check are in the [verification guide](../verification/README.md).

## F.2. An explicit three-user bound

**Proposition F.2.** For every $r\ge2$,
$$
0\le M_{3,r}-\log Z_{3,r}<0.0375\log2 .
$$

*Proof.* Put $\mu_i=\mathbb E U_i$, $p=(\sum\mu_i)/3$, $\psi(t)=(1-t)_++(t-2)_+$ and $W=\sum\mathbb E g(U_i)-\mathbb E g(\{T\})$. Thus $W\ge0$ by Lemma 2.3. Interpolating a quadratic between adjacent integers gives $(T-3/2)^2+g(\{T\})=1/4+2\psi(T)$. Taking expectations yields
$$
\mathbb E\psi(T)=1/4+3(p-1/2)^2-\tfrac12\sum(\mu_i-p)^2-W/2.
$$
Use the reference law on the full output grid proportional to $\exp[-\eta\psi(t)]$, $0<\eta\le3/2$. Its normalizer is
$$
N_r(\eta)=r+1+2(1-e^{-\eta})/(e^{\eta/r}-1).
$$
If $Z=t-3/2$ under this reference law, it is symmetric and $\mathbb EZ^2\le3/4+1/(2r)\le1$ because the weights decrease away from the center. Since $|Z|\le3/2$, induction gives $\mathbb EZ^{2k}\le(2k-1)!!$. Thus $\mathbb E e^{vZ}\le e^{v^2/2}$, and the tilt $v=3(p-1/2)$ gives relative entropy at least $9(p-1/2)^2/2$. Subtract this from the cross-entropy to obtain
$$
H(S)\le\log N_r(\eta)+\eta/4-(9/2-3\eta)(p-1/2)^2
       -(\eta/2)\sum(\mu_i-p)^2-(\eta/2)W.
\tag{F1}
$$
For $\eta=\log(9/4)$ set $c=1+2(1-e^{-\eta})/\eta$ and $\lambda=A_3/A_2$. From $1/(e^x-1)\le1/x-1/2+x/12$ for $x>0$ we obtain
$N_r(\eta)\le cr+e^{-\eta}+\eta(1-e^{-\eta})/(6r)\le c(r+\lambda-1)$.
The last two additive terms sum to less than $0.4821$ at $r\ge2$, whereas $c(\lambda-1)>0.5707$. Equation (F1) gives $\eta/4+\log(c/A_2)<0.037471\log2$ above the candidate. ∎

**Six-symbol certificate.** At $r=5,\eta=1$, (F1) implies that any competitor reaching the candidate has $\sum(\mu_i-1/2)^2+W<29/1000$. Indeed this follows from $e^{471/2000}N_5(1)<8/3^{3/4}+8\sqrt2$. Bounds $e^{471/2000}<1.265542$, $e^{-1/5}<0.818731$, $3^{3/4}<2.279508$, and $\sqrt2>1.414213$ suffice. Also $W/2\ge\mathbb E\min(U_iU_j,(1-U_i)(1-U_j))$ for each pair by merging that pair first. Bounding the three means over their respective vertex ranges and minimizing these pair contributions over vertices yields the extra exclusion used in the verifier. The bound with nearest-endpoint distances follows from $\min(xy,(1-x)(1-y))\ge\min(x,1-x)\min(y,1-y)$.

## F.3. An exact finite test for the continuous conjecture

Let $N_{n,r}$ be the maximum output entropy when the first $n-1$ integer users may use $0,\ldots,r$ and the last may use $0,\ldots,r-1$. Let $C_n$ be the supremum of the differential entropy of a sum of independent $[0,1]$ inputs whose sum has a density. Individual inputs may have atoms. Write $m=n-1$.

**Proposition F.3.** For each $n\ge2$,
$$
C_n=\sup_{r\ge2}(N_{n,r}-\log r)
    =\lim_{r\to\infty}(N_{n,r}-\log r).
$$
At each fixed $r$, $N_{n,r}-\log r$ is exactly the continuous optimum with the first $m$ inputs restricted to the $1/r$ grid. In particular $C_n=h_m$ holds if and only if $N_{n,r}=\log r+h_m$ for every $r$.

*Proof.* With the first $m$ continuous inputs on that grid, the last input $F$ must have a density whenever the sum has a density, because the ordinary sum has an atom and convolution is a positive mixture of translates. Conditional on $J=\{rF\}$, $\lfloor rF\rfloor\in\{0,\ldots,r-1\}$ almost surely. For the continuous sum $S_c$ one has
$$
h(S_c)=h(J)-\log r+H(\lfloor rS_c\rfloor\mid J)\le N_{n,r}-\log r.
$$
The chain rule follows by splitting the output density into unit cells after rescaling. Conversely take an optimizing short-alphabet system, divide its inputs by $r$, and add independent uniform noise on $[0,1/r]$ to the last one. The disjoint cells realize the bound with equality. Uniform short input and fair ordinary endpoints attain $\log r+h_m$.

To pass to all continuous laws, start with any sum of finite differential entropy. Replace each input by $(1-\epsilon)X_i+\epsilon V_i$, with independent smooth probability densities for $V_i$ supported in $(0,1)$. The sum's entropy decreases by at most $-\log(1-\epsilon)$ by concavity under mixing translations. Now round just the first $m$ inputs to the $1/r$ grid. Convolution with the last smooth compactly supported density makes the sum densities converge uniformly by its modulus of continuity. Common bounded support and bounded densities imply convergence of entropy. Let $\epsilon$ go to zero. This proves the lower limit along all integers $r$. ∎

If a short model at one $r$ exceeds $\log r+h_m$ by $\varepsilon>0$, it also gives counterexamples to the original discrete conjecture at every alphabet span $qr$ for which $qr A_m(e^\varepsilon-1)>A_n-A_m$. Multiply the first $m$ inputs by $q$ and replace the last by $qX_n+V$, with $V$ independent and uniform on $0,\ldots,q-1$. This adds exactly $\log q$ to the output entropy.

For comparison, the unrestricted finite model satisfies $M_{n,r}\le\log(r+1)+C_n$ by scaling by $1/(r+1)$ and adding a uniform cell to one user. Together with $M_{n,r}\ge N_{n,r}$, this proves $\lim_{r\to\infty}(M_{n,r}-\log r)=C_n$. Theorem 1.2 now gives $0\le C_n-h_{n-1}\le C n^{-41/40}$ with no symmetry constraint.

**Proposition F.4 (fixed grid input laws).** Fix the law $R$ of the ordinary integer sum, and let $L_R,S_R$ be the best output entropies over the last input in the full and short alphabet. In the alphabet of span $qr$, if the ordinary inputs are restricted to the dilations of those very same laws by $q$, the best output entropy is
$$
\log\!\left(e^{L_R}+(q-1)e^{S_R}\right).
$$
Indeed the final input determines the residue modulo $q$. Residue zero gives the full optimization, and each other residue gives the short one. Optimize the final law on each residue independently, then give the residue classes weights proportional to their entropy exponentials.

For example, the short model at $r=2$ has exact maximum $\log2+h_m$. For positive input weights, the polynomial for each ordinary user is a quadratic with roots of strictly negative real part, and the last polynomial is linear of the same kind. By the Hermite–Biehler theorem the even- and odd-coefficient polynomials of their product have only nonpositive real zeros. Each has degree at most $m$, so the quotient conditional on parity is a sum of at most $m$ coins and has entropy at most $h_m$. Continuity covers zero weights. This uses the parity argument in Kovačević's ternary paper. Combining its full theorem with Proposition F.4 gives the conjectured full value for all $n$ when ordinary users can freely choose $0,d,2d$ and the final user any integer in $[0,2d]$. [Ternary theorem and parity argument](https://arxiv.org/html/2605.11831v1)

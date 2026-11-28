# Rényi entropy, symmetric pairs and two uses of the channel

Anonymous companion to *Maximum Shannon entropy for bounded integer sums with many summands*, version 1.0, 28 November 2026. The $X_i$ are independent on $\{0,\ldots,r\}$. Use $b_d$, $S$, $K$, $J$ and $d_j$ from [the manuscript](../paper.md). A symmetric input is invariant under $x\mapsto r-x$.

## R.1. All positive orders under symmetry

For $\alpha>0$, $\alpha\ne1$, set $L_d=\sum_k b_d(k)^\alpha$, $A_d(\alpha)=L_d^{1/(1-\alpha)}$, and $Z_\alpha=A_n(\alpha)+(r-1)A_{n-1}(\alpha)$. Use the Shannon limits at one and the min-entropy limit at infinity. The Rényi entropy of $P$ is $(1-\alpha)^{-1}\log\sum_s P(s)^\alpha$.

**Proposition R.1.** If at least $n-1$ users are symmetric, $\max H_\alpha(S)=\log Z_\alpha$ for every positive order, including infinity. At every finite positive order the optimizer is unique up to permutation. Its distinguished law is (2) of the manuscript with $A_d$ replaced by $A_d(\alpha)$. For Shannon entropy and a prescribed residue law $w$, set $q_w(kr+j)=w_jb_{d_j}(k)$. Every admissible output $P$ satisfies
$$
H(P)+D(P\Vert q_w)\le H(w)+\sum_j w_j h_{d_j}.
$$
The optimum on the right is attained by the fair endpoint users and a free user assigning $w_0/2$ to each endpoint and $w_j$ to each interior $j$.

*Proof.* Let $g_d=b_d^{\alpha-1}/L_d$ on its binomial support. We need $\mathbb E g_{d_J}(K)\ge1$ for $\alpha>1$ and $\le1$ for $0<\alpha<1$. The test is invariant under reflection of the total. With all other users symmetric this allows reflection averaging of the one arbitrary user in the test's linear expectation. Condition on all the symmetric radii as in Lemma 2.2. The all-endpoint case is an identity. Otherwise there is a strictly interior pair of values.

For $1<\alpha\le2$, concavity of $x^{\alpha-1}$ and $L_n\le L_{n-1}$ give $g_n(k)\ge[g_{n-1}(k-1)+g_{n-1}(k)]/2$ at every interior integer. Smooth one interior user as in Lemma 2.2 and apply (9) to $g_{n-1}$. For $\alpha<1$, both comparisons reverse by convexity of the negative power, $L_n\ge L_{n-1}$ and monotonicity away from the center. All evaluated negative powers are at positive masses.

For $\alpha>2$, extend $g_d$ by zero off its support. Let $m$ users take endpoints and the remaining $d=n-m>0$ take interior pairs. Increase the latter radii proportionately by a sufficiently small positive factor and add a still smaller symmetric continuous noise to one such user. All values stay in bounds. Former noninteger sums remain in the same bin. An integer interior subtotal $\ell<d/2$ moves to its left bin, one above $d/2$ to its right bin, and the central atom splits evenly. Write $U_m(\ell)=\mathbb E g_n(B_m+\ell)$ and $V_m(\ell)=\mathbb E g_{n-1}(B_m+\ell)$ with $B_m$ fair. It suffices to show
$$
U_m(\ell)\ge V_m(\ell-1)\qquad(0\le\ell\le\lfloor(n-m)/2\rfloor).
\tag{R1}
$$
Reflection gives the other half and equality of the two bin choices at the middle. At $m=0$, $b_n(\ell)\ge b_{n-1}(\ell-1)$ in the left half and $L_n\le L_{n-1}$. Both $U,V$ obey the neighboring average recursion in $m$, so only the newly encountered even center needs a separate proof.

For $d=2s$, put $a=\alpha-1$, $u_k=b_m(k-s)$ and $M_k=(b_{n-1}(k-1)^a+b_{n-1}(k)^a)/2$. Symmetry gives $V_m(s-1)=\sum u_k M_k/L_{n-1}$. The ratio
$b_n(k)^a/M_k=2/[(2k/n)^a+(2-2k/n)^a]$ increases towards the center. So does $u_k/b_n(k)$, since on its support it is proportional to $\prod_{i=0}^{s-1}(k-i)(n-k-i)$. Their nonnegative covariance under weights $b_n(k)M_k$ gives
$$
\frac{\sum u_k b_n(k)^a}{\sum u_k M_k}
\ge \frac{L_n}{\sum b_n(k)M_k}\ge \frac{L_n}{L_{n-1}} .
$$
For the second inequality expand $b_n$ and $M_k$ as adjacent averages. Two of the four sums equal $L_{n-1}$ and Hölder bounds each of the two cross terms by $L_{n-1}$. This proves (R1). Compare with the displaced configuration and use (9) to complete the linear test inequality.

For the candidate output $q_\alpha(kr+j)=A_{d_j}(\alpha)b_{d_j}(k)/Z_\alpha$, one has $q_\alpha^{\alpha-1}=Z_\alpha^{1-\alpha}g_{d_j}(k)$. The tangent inequality for the strictly convex or strictly concave function $x^\alpha$ now gives the claimed bound and equality only at $P=q_\alpha$. Limits give the extremal values at one and infinity. Differentiating the linear inequality from the right at one yields $\mathbb E[\log b_{d_J}(K)+h_{d_J}]\ge0$ because all terms of the finite sum are smooth on their respective supports. This is exactly the fixed-$w$ Shannon bound above. Optimizing $w$ and using the relative entropy equality case gives the unique Shannon output. At finite positive orders the semicircle root argument in manuscript Section 7 recovers the input laws. ∎

The symmetry assumption can be relaxed when inputs come in disjoint pairs whose *sum* is symmetric about $r$. Any remaining inputs are symmetric except possibly one. To see this, for such a pair put $A=X/r$, $B=1-Y/r$, $U=|A-B|$. For $0<t\le1/2$ write $a_L,a_H,b_L,b_H$ for the probabilities of the low interval $[0,t)$ and the high interval $(1-t,1]$. Symmetry of $A-B$ and independence imply
$$
\Pr(U>1-t)\le2\min(a_H b_L,a_L b_H)\le a_L b_L+a_H b_H\le\Pr(U<t).
$$
Taking one-sided limits and complements gives stochastic domination of $U$ by $1-U$. The antithetic quantiles $u,v$ of $U$ can therefore be coupled with $u+v\le1$. Given this pair, $(u+v)\varepsilon_1/2+|u-v|\varepsilon_2/2$ takes $\pm u,\pm v$ equally often, so its mixture has law $A-B$. Both sign amplitudes fit in two unit input ranges upon recentering. This yields conditionally symmetric virtual pairs, independently between groups. The linear tests above apply conditionally because the group sums remain on the original grid and the off-grid rounding argument uses only the individual range bounds and the grid support of the total. Averaging gives Proposition R.1 for this enlarged class as well.

For each fixed $n,r$ the unrestricted formula also holds for all orders in some open neighborhood of two. At order two the input solution from Theorem 1.3 is unique. Moving ordinary mass at the optimum from an endpoint to an interior $y$ strictly increases $\sum p^2$. In the linear test the distinguished residue $r-y$ changes the conditional expectation to $L_{n-1}/L_n=2n/(2n-1)>1$, while the other classes give one by binomial reflection (here $L_d=\sum b_d^2$). Strictness of these finitely many directions persists in a neighborhood of the maximizer and of order two. On the remaining endpoint face parametrize by the endpoint coin biases and the distinguished residue weights. For coin biases $t_i$ their collision term is the integral of $\prod_i[\cos^2(u/2)+(2t_i-1)^2\sin^2(u/2)]$ with measure $du/(2\pi)$. At fairness it has a positive diagonal Hessian. The weight part is a positive definite quadratic on the weight simplex and mixed derivatives vanish at fairness. Local strict convexity therefore persists for the power sum near two. Fair biases are stationary by simultaneous reflection of the coin variables within each residue class, and the weight optimum is the one above. Compactness and uniqueness at order two exclude distant minimizers as $\alpha\to2$. This argument does not quantify the order interval.

## R.2. Collision probability with two uses

**Proposition R.2.** Let $c$ denote the one-use optimum (5). If $n\ge3$ and each user may correlate its two symbols across time, while different users remain independent, the two-use minimum collision probability is strictly smaller than $c^2$. A relative improvement of at least $(2n-1)^{-2}$ is attainable for $n\ge4$, and at least $1/225$ for $n=3$, uniformly in $r$. This compares the full two-dimensional output tuples.

*Proof.* Put $u=(\delta_0+\delta_r)/2$, $v=(\delta_0-\delta_r)/2$. Give two endpoint users joint laws $u\otimes u+\varepsilon v\otimes v$ and $u\otimes u-\varepsilon v\otimes v$, valid for $|\varepsilon|\le1$. All remaining users repeat their one-use laws independently. Write $R$ for the remaining one-use convolution, $q=u*u*R$ and $D=v*v*R$. The tuple output is $q\otimes q-\varepsilon^2 D\otimes D$. Its collision probability is
$$
c^2-2\varepsilon^2\langle q,D\rangle^2+\varepsilon^4\|D\|_2^4.
$$
Parseval gives a strictly negative $\langle q,D\rangle$, since its negative is the average of $|\widehat R(t)|^2\cos^2(rt/2)\sin^2(rt/2)$. For the quantitative bound write $w_j$ for the optimal collision residue weight and $\ell_d=\sum b_d^2$. The row of $D$ is $w_j e_{d_j}$ with $e_d=[(\delta_0-\delta_1)/2]^{*2}*b_{d-2}$. Binomial ratios give $-\langle b_d,e_d\rangle=\ell_d/(2d-1)$ and $\|e_d\|_2^2=3\ell_d/[(2d-1)(2d-3)]$. Because $w_j^2\ell_{d_j}=cw_j$, the probability relative to $c^2$ equals $1-2\varepsilon^2 a^2+\varepsilon^4 b^2$ with $a=\sum w_j/(2d_j-1)$ and $b=\sum 3 w_j/[(2d_j-1)(2d_j-3)]$. For $n\ge4$ use $b\le a$, $\varepsilon=1$. For $n=3$ use $b\le3a$, $\varepsilon=1/3$. ∎

At $n=r=3$, $\varepsilon=1/2$ changes $14400/1048576$ to $14263/1048576$ with the same single-use output marginals. The exact two-use optimum remains open. Earlier vector-channel work includes the higher-order nonadditivity example of Ajjanagadde and Polyanskiy. [Earlier two-user result](https://doi.org/10.1109/ALLERTON.2015.7447036)

## R.3. Why reflection does not settle Shannon entropy

Two independent inputs with respective probability numerators $(1,8,11,0)$ and $(0,11,8,1)$ over 20 have output numerators $(0,11,96,186,96,11,0)$ over 400. Replacing each input by its reflection average changes the output to $(1,38,399,724,399,38,1)/1600$. Shannon entropy decreases by approximately $0.000360018010$ nats. With a common denominator the sign follows by comparing the integer products $\prod_s u_s^{u_s}$ of the two sets of numerators, with $0^0=1$. This is the reason the manuscript reflects conditional-variance coefficients in the Shannon proof. [Exact example check](../verification/check_examples.py)

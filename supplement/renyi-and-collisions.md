# Rényi entropy, symmetric pairs and two uses of the channel

Anonymous companion to *Maximum Shannon entropy for bounded integer sums with many summands*, version 1.2, 12 December 2026.

Different notions of entropy reward flatness in different ways. Order two penalizes the sum of squared probabilities. Large orders place more emphasis on the highest peaks, while orders below one give greater weight to rare outcomes. How much of the optimizer survives this change?

For the one-use problem we give three answers.

| Input assumption | Rényi orders covered | Argument |
|---|---|---|
| At most one input is asymmetric | All positive orders, including the limit at infinity | R.1 |
| Some inputs are grouped into symmetric sums of pairs, as specified below | The same orders | R.1a |
| No symmetry assumption | Order two and an open neighborhood depending on $n,r$ | [Theorem 1.3](../paper.md#theorem-1-3) and R.1b |

R.2 works out how dependence between two uses helps even when each separate output already has the optimal law. R.3 shows why the reflection argument at order two fails at order one.

## R.1. All positive orders under symmetry

We use the notation of [Section 1](../paper.md). The inputs are independent on $\{0,\ldots,r\}$. Symmetry of an input means invariance under $x\mapsto r-x$. For $0<\alpha<\infty$, $\alpha\ne1$, define

$$
H_\alpha(P)=\frac{\log\sum_s P(s)^\alpha}{1-\alpha},\qquad
L_d=\sum_k b_d(k)^\alpha,\qquad A_d(\alpha)=L_d^{1/(1-\alpha)}.
$$

At one, use Shannon entropy. At infinity use $H_\infty(P)=-\log\max_s P(s)$. In all cases $A_d(\alpha)=\exp H_\alpha(b_d)$ and $Z_\alpha=A_n(\alpha)+(r-1)A_{n-1}(\alpha)$.

**Proposition R.1.** If at least $n-1$ inputs are symmetric, $\max H_\alpha(S)=\log Z_\alpha$ for every positive order including infinity. At every finite positive order the optimizer is unique up to permutation. Its distinguished law is (2) of the manuscript with $A_d$ replaced by $A_d(\alpha)$. For Shannon entropy the sharper fixed-row inequality of [Proposition 2.4](../paper.md#proposition-2-4) also holds.

### Why a single linear test suffices

For finite $\alpha\ne1$, let $q_\alpha(kr+j)=A_{d_j}(\alpha)b_{d_j}(k)/Z_\alpha$. This law is attained by the claimed inputs. On the binomial support define

$$
g_d(k)=\frac{b_d(k)^{\alpha-1}}{L_d}.
$$

The derivative of $x^\alpha$ at $q_\alpha(kr+j)$ is $\alpha Z_\alpha^{1-\alpha}g_{d_j}(k)$. Also $\mathbb E g_d(B_d)=1$. Thus the tangent inequality for $x^\alpha$ proves optimality as soon as we know

$$
\mathbb E g_{d_J}(K)\ge1 \quad(\alpha>1),\qquad
\mathbb E g_{d_J}(K)\le1 \quad(0<\alpha<1).
$$

For example, for $\alpha>1$ the tangent gives $\sum_s P(s)^\alpha\ge\sum_s q_\alpha(s)^\alpha$ once the first test holds. Division by $1-\alpha<0$ gives the desired entropy direction. For $\alpha<1$ both the tangent and the sign of $1-\alpha$ change. Strict convexity or concavity gives equality only at $P=q_\alpha$.

The test is invariant under reflection of the total. With the other inputs symmetric, we may replace the one arbitrary input by its reflection average **inside this linear expectation**. Condition on all distances from the center, as in Lemma 2.2. If every input uses endpoints, the test averages to one. Otherwise at least one input takes a pair of interior values, possibly coincident at the center.

### Orders up to two

For $1<\alpha\le2$, $g_{n-1}$ increases towards the center. Concavity of $x^{\alpha-1}$ and $L_n\le L_{n-1}$ give

$$
g_n(k)\ge\tfrac12[g_{n-1}(k-1)+g_{n-1}(k)]
$$

at every interior integer. Here $b_n$ is the average of $b_{n-1}$ and its shift, which also explains the comparison of $L_n$ and $L_{n-1}$. Add small symmetric continuous noise to an interior input. Noninteger sums keep their bins. At an integer the new score is the average on the right. The old score is therefore at least the perturbed one, which has expectation at least one by (9).

For $0<\alpha<1$ the negative power is convex, $L_n\ge L_{n-1}$, and the score increases away from the center. Both inequalities reverse, the second by applying (9) to $-g_{n-1}$. Every negative power evaluated here is at a strictly positive mass.

### Orders above two need a different boundary comparison

When $\alpha>2$ the numerator in $g_d$ is a convex power. We can no longer justify an equal split of each boundary mass by concavity. Instead, move the interior pairs slightly farther from the center. Boundary hits then move outwards. The contribution of the fair endpoint coins will allow us to control this change.

Extend $g_d$ by zero outside its support. Suppose $m$ inputs take endpoints and the remaining $d=n-m>0$ take interior pairs. Multiply the latter distances from $1/2$ by the same factor $1+\epsilon$. Add still smaller symmetric continuous noise to one of those inputs. All values stay in $[0,1]$ on the normalized scale. The choices can be made after fixing the distances because there are only finitely many sums.

An interior subtotal $x$ moves to $x+\epsilon(x-d/2)$ before the noise is added. Noninteger sums keep their bins, integers $\ell<d/2$ move to the bin on their left, integers above $d/2$ move right, and a central atom splits evenly. Average over the $m$ fair endpoint coins first. Put

$$
U_m(\ell)=\mathbb E g_n(B_m+\ell),\qquad
V_m(\ell)=\mathbb E g_{n-1}(B_m+\ell).
$$

The needed comparison is

$$
U_m(\ell)\ge V_m(\ell-1)\qquad(0\le\ell\le\lfloor(n-m)/2\rfloor).
\tag{R1}
$$

Reflection gives the right half and makes the two new bin expectations equal at the middle. At $m=0$ we have $b_n(\ell)\ge b_{n-1}(\ell-1)$ on this half by the binomial ratios. Also $L_n\le L_{n-1}$. To pass from $m-1$ to $m$, average the two inequalities at $\ell,\ell+1$ since $B_m$ adds a fair coin. Both previous inequalities are available except when $n-m=2s$ and $\ell=s$. We prove that central case directly.

Write $a=\alpha-1$, $u_k=b_m(k-s)$ and $M_k=(b_{n-1}(k-1)^a+b_{n-1}(k)^a)/2$. Symmetry gives $V_m(s-1)=\sum_k u_k M_k/L_{n-1}$. Two ratios increase towards the center,

$$
\frac{b_n(k)^a}{M_k}=\frac{2}{(2k/n)^a+(2-2k/n)^a},\qquad
\frac{u_k}{b_n(k)}\ \propto\ \prod_{i=0}^{s-1}(k-i)(n-k-i)
$$

with the second formula on the support of $u$ and value zero elsewhere. For the first ratio use convexity of the power $a>1$. For the second, each factor pair increases up to the middle. Their covariance under weights proportional to $b_n(k)M_k$ is nonnegative. Indeed twice the covariance is the expectation of the product of the two differences at independently sampled indices, which is pointwise nonnegative. Rearrangement gives

$$
\frac{\sum_k u_k b_n(k)^a}{\sum_k u_k M_k}
\ge\frac{L_n}{\sum_k b_n(k)M_k}\ge\frac{L_n}{L_{n-1}} .
$$

For the second step expand both adjacent averages. Two of the four sums equal $L_{n-1}$. Each cross term is at most $L_{n-1}$ by Hölder with exponents $\alpha$ and $\alpha/(\alpha-1)$. This proves (R1). The old expectation dominates the one after displacement, and (9) bounds the latter below by one.

### Equality and limiting orders

For $\alpha=1$, Section 2.4 gives the argument directly. With $q_w(kr+j)=w_j b_{d_j}(k)$, it proves

$$
H(P)+D(P\Vert q_w)\le H(w)+\sum_j w_j h_{d_j}.
$$

The same test follows by differentiating the first linear inequality at $\alpha=1$ from the right. The derivative of $g_d(k)$ there is $\log b_d(k)+h_d$. All terms are smooth on their finite supports.

At every finite positive order we have a unique maximizing output. Its distinguished factor has positive interior masses, so Section 7.3 recovers all input laws. Passing to the limit in the bounds and the attaining laws gives the formula at infinity. The argument does not assert uniqueness there. ∎

## R.1a. It can suffice for a pair's sum to be symmetric

**Extension of R.1.** Some inputs may be arranged in disjoint pairs whose sums are symmetric about $r$. Of the remaining unpaired inputs at most one may be asymmetric. The same bounds and equality conclusions hold. One example is a pair of independent inputs with laws that are reflections of each other.

*Proof.* We only need to preserve the distribution of each pair's sum. For one pair put $A=X/r$, $B=1-Y/r$ and $U=|A-B|$. Then $A-B$ is symmetric about zero. We show that its law is a mixture of laws of sums of two symmetric centered variables, each taking values in $[-1/2,1/2]$.

For $0<t\le1/2$ let $a_L,a_H$ be the probabilities for $A$ of the intervals $[0,t)$ and $(1-t,1]$, and define $b_L,b_H$ for $B$. By symmetry of $A-B$ its opposite tails have the same probability. Independence and the arithmetic-geometric mean inequality give

$$
\Pr(U>1-t)\le2\min(a_Hb_L,a_Lb_H)
\le a_Lb_L+a_Hb_H\le\Pr(U<t).
$$

For the last inequality, two points in the same one of these intervals differ by less than $t$. Taking one-sided limits and complements gives $\Pr(U>x)\le\Pr(1-U>x)$ over the whole interval. Thus if $u,v$ are quantiles of $U$ at opposite uniform ranks $s,1-s$, we have $u+v\le1$ almost surely.

Given $u,v$, take independent fair signs $\varepsilon_1,\varepsilon_2$. The sum

$$
(u+v)\varepsilon_1/2+|u-v|\varepsilon_2/2
$$

takes the values $u,-u,v,-v$ equally often, counting multiplicities. Its mixture has the law of $A-B$. Both amplitudes are at most $1/2$. After recentering each summand at $1/2$, the sum has the required law of $(X+Y)/r$.

Make these mixtures independently for different pairs. Conditional on the ranks, the new individual inputs can be off the original grid, but the pair totals remain on it. The proof of the linear tests in R.1 uses the range and symmetry of the individual inputs and the grid support of the total. It therefore applies conditionally. Average the linear inequalities over the ranks and then use the same tangent and factorization arguments for the original grid inputs. ∎

## R.1b. A neighborhood of order two without symmetry

**Local extension in the order.** For each fixed $n,r\ge2$ there exists $\varepsilon_{n,r}>0$ such that the formula and uniqueness in R.1 hold with no symmetry assumption for $|\alpha-2|<\varepsilon_{n,r}$. The proof provides no uniform width for this interval.

*Proof.* Work near $\alpha=2$ with $\alpha>1$, where maximizing Rényi entropy is equivalent to minimizing the power sum $F_\alpha(P)=\sum_s P(s)^\alpha$. By [Theorem 1.3](../paper.md#theorem-1-3) the minimizers at two are a finite set of permutations of the same system. Fix one ordering. The optimal output $q$ has full support, so the power sum is smooth in the nearby input probabilities and in $\alpha$.

**Leaving the endpoint face costs strictly more.** At the order-two minimum, shift probability from either endpoint of an ordinary input to an interior symbol $y$. The directional derivative of $F_2$ is $2c$ times the change in the expected score $g_{d_J}(K)$ of R.1, with $c=\|q\|_2^2$. Condition on the distinguished residue $\ell$. With the ordinary symbol fixed at an endpoint the expected score is one in every row, by reflection of adjacent shifts of a binomial count.

After the move, $\ell=0$ gives a fair count of $n-1$ coins in the new nonzero row. For $\ell\ne0,r-y$ there are $n-2$ coins with carry zero or one. Again reflection makes either carry give the same average score as their fair mixture. At $\ell=r-y$, however, the new row is zero and its count is $1+B_{n-2}$. The expected score there is

$$
\frac{\sum_k b_{n-2}(k)b_n(k+1)}{L_n}
=\frac{L_{n-1}}{L_n}=\frac{2n}{2n-1}>1 .
$$

The middle identity is Vandermonde's convolution. This row has positive probability. All finitely many such derivative signs therefore persist in a neighborhood. Moving any ordinary interior mass back to an endpoint decreases the power sum there, so a nearby minimizer must lie on the endpoint face.

**On the face, the Hessian is positive definite.** Use the ordinary coin biases, the distinguished split between endpoints and the row probabilities as local coordinates. Each conditional law is a sum of coins, with the extra distinguished coin only in row zero. For coin biases $t_i$ its conditional collision probability is

$$
\int_{-\pi}^{\pi}
\prod_i[\cos^2(u/2)+(2t_i-1)^2\sin^2(u/2)]\,\frac{du}{2\pi}.
$$

At fairness all first derivatives in the biases vanish, all mixed second derivatives in distinct biases vanish, and each diagonal second derivative is strictly positive. The full collision probability sums these expressions with positive weights $w_j^2$. Every bias occurs in at least one row. The row-weight term is a positive definite quadratic restricted to the simplex, and mixed derivatives between biases and weights vanish. Thus the Hessian on the face is positive definite and remains so locally for orders close to two.

For these orders the fair biases are still stationary. Simultaneously reversing the coins in any row reverses its count probabilities without changing the power sum. At the fair biases the row-weight optimum is proportional to $A_{d_j}(\alpha)$, by minimizing $\sum_j w_j^\alpha L_{d_j}$. This gives a stationary point in the neighborhood and strict convexity there gives uniqueness.

Finally, if global minimizers for orders converging to two stayed outside neighborhoods of all the permuted solutions, a convergent subsequence would yield another order-two minimizer. This contradicts Theorem 1.3. ∎

## R.2. Collision probability with two uses

**Proposition R.2.** Let $c$ denote the one-use minimum (5). For $n\ge3$ each user can correlate its two symbols while the users remain mutually independent, giving a collision probability strictly below $c^2$ for the whole pair of sums. A relative improvement of at least $(2n-1)^{-2}$ for $n\ge4$ and at least $1/225$ for $n=3$ holds uniformly in $r$.

[Proposition 7.1](../paper.md#proposition-7-1) gives the construction and proof. The output law in each coordinate remains the optimal one-use law $q$. For the two chosen users the probabilities of repeating their first choice are $(1+\varepsilon)/2$ and $(1-\varepsilon)/2$. Their opposite preferences cancel the first-order change in the joint output.

### A fully worked four-symbol example

With $n=r=3$ the row weights are $(3/8,5/16,5/16)$ and the binomial trial counts are $3,2,2$. Section 7.4 gives

$$
a=\frac{3/8}{5}+\frac{5/8}{3}=\frac{17}{60},
\qquad b=\frac{3/8}{5}+\frac58=\frac7{10}.
$$

Relative to independent repetition the collision probability is $1-2\varepsilon^2 a^2+\varepsilon^4 b^2$. At $\varepsilon=1/2$ this is $14263/14400$. Since $c=15/128$, the collision probability falls from $14400/1048576$ to $14263/1048576$.

Within this family we can also find the best parameter. The ratio is a quadratic in $\varepsilon^2$, minimized for $\varepsilon=\min(1,a/b)$ on $[0,1]$. Here $\varepsilon=17/42$ gives the still smaller value

$$
c^2(1-a^4/b^2)=\frac{6266879}{462422016}.
$$

The exact optimum among all possible two-use laws remains open here. For $2k$ uses, independent repetition of $k$ such pairs multiplies the collision probabilities. A relative factor $1-\gamma_n$ per pair gives at least $-\tfrac12\log(1-\gamma_n)$ extra order-two entropy per use. This is a statement about vectors of sums. It leaves the single-use result unchanged.

See the [rational checks](../verification/check_examples.py) and the [earlier two-binary-user construction of Ajjanagadde and Polyanskiy](https://doi.org/10.1109/ALLERTON.2015.7447036).

## R.3. Why reflection does not settle Shannon entropy

Take independent inputs with probability numerators $(1,8,11,0)$ and $(0,11,8,1)$ over 20. Replace each law by its average with its reflection. On the common denominator 1600 the output changes as follows.

| Experiment | Output numerators | Sum of squared numerators |
|---|---|---:|
| Original | $0,44,384,744,384,44,0$ | 852,320 |
| After averaging | $1,38,399,724,399,38,1$ | 845,468 |

Collision probability decreases, exactly as Section 7.1 predicts. Shannon entropy also decreases, by approximately $0.000360018010$ nats. So one criterion improves and the other worsens. If $a_s,b_s$ are the two rows of numerators, the sign follows from $\prod_s a_s^{a_s}<\prod_s b_s^{b_s}$ with $0^0=1$. The [integer comparison](../verification/check_examples.py) avoids reliance on the rounded decimal. This is Example 2 of the paper.

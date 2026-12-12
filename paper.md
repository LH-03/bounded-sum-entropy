# Maximum Shannon entropy for bounded integer sums with many summands

Anonymous manuscript for review, version 1.2, 12 December 2026

## Abstract

How should $n$ independent random variables on $\{0,\ldots,r\}$ be distributed to maximize the Shannon entropy of their sum? Write $h_d$ for the entropy of a fair binomial count with $d$ trials. We prove Kovačević’s conjecture for $n\ge C r^8$ with an absolute constant $C$. The maximum is $\log(e^{h_n}+(r-1)e^{h_{n-1}})$ and the optimizer is unique up to permutation. Each of $n-1$ inputs chooses the two endpoints with equal probabilities. The remaining input determines the residue of the sum modulo $r$. By estimating how much variance remains after observing this residue, we prove an $O(n^{-41/40})$ bound on the entropy gap and quantitative stability in Wasserstein distance, uniformly in $r$. For all sufficiently large $n$, at most two inputs at any maximizer can have full support, regardless of alphabet size. We also determine the minimum collision probability and all minimizing input laws for every $n,r\ge2$. For $n\ge3$ we show that dependence across two channel uses improves on independent repetition.

**Keywords.** Shannon entropy, integer sums, extremal distributions, conditional variance, collision probability.

## 1. How much randomness survives addition?

Three people independently choose numbers from $\{0,1,2,3\}$. We see only the sum. If they all choose uniformly, the sum is twelve times as likely to be 4 as to be 0. Indeed, twelve of the 64 ordered triples give 4, and only one gives 0. Many of the choices that make the inputs unpredictable become indistinguishable after addition.

One way to spread out the sum is to have each person toss a fair coin and choose 0 or 3. This goes too far. Six of the ten possible sums disappear. Now let just the third person use all four symbols. The first two people produce a random multiple of 3, and the third can fill in the gaps. With suitable probabilities the entropy of the sum rises from 2.984 bits for uniform inputs to 3.196 bits, close to the ceiling of $\log_2 10\approx3.322$ bits.

![Output probabilities at each integer from 0 through 9 for three uniform inputs, three fair endpoint inputs, and two fair endpoint inputs plus the distinguished law.](figures/three-summands.png)

*Figure 1. Three ways to use the same four symbols.* Bar heights are probabilities on a common scale. In the last panel two inputs are fair on $\{0,3\}$ and the third has probabilities approximately $(0.1914,0.3086,0.3086,0.1914)$.

Kovačević [1] proposed that this division of roles is optimal for every number of inputs and every finite interval of integers. The difficulty is to rule out a competing strategy in which several inputs share the task of filling the gaps. Independence allows them to do this even when their individual laws are very different.

### 1.1. The candidate and its two sources of entropy

Let $n,r\ge2$ be integers. Take independent $X_1,\ldots,X_n$ with arbitrary laws on $\{0,\ldots,r\}$. Let $S=\sum_i X_i$, and write $M_{n,r}$ for the maximum of $H(S)$ over these laws. A maximum exists by continuity on a product of compact simplices. We use natural logarithms except where bits are specified, and set $0\log 0=0$. Thus $H(P)=-\sum_x P(x)\log P(x)$.

Write $B_d$ for the number of heads in $d$ independent fair coin tosses. Define

$$
b_d(k)=2^{-d}\binom{d}{k},\qquad h_d=H(B_d),\qquad
A_d=e^{h_d},\qquad Z_{n,r}=A_n+(r-1)A_{n-1}.
\tag{1}
$$

Take $b_d(k)=0$ off $\{0,\ldots,d\}$. For a uniform law on $m$ points the exponential of its entropy is $m$. In this sense $A_d$ counts the effective number of outcomes of $B_d$.

Write the observed sum uniquely as $S=rK+J$, with $0\le J<r$. Think of the possible sums as an array. Row $j$ contains the numbers with residue $j$ in order of increasing quotient $K$. Suppose $n-1$ inputs are fair on $\{0,r\}$. The last input chooses the row. In row zero it can still choose between 0 and $r$, so we let it toss one more fair coin. In every other row its value is already determined.

When $n=r=3$, the last panel of Figure 1 has the following three rows. The probabilities in each vector sum to one within that row.

| Residue $j$ | Possible sums | Law within the row | Entropy in bits |
|:---:|:---|:---|---:|
| 0 | $0,3,6,9$ | $(1,3,3,1)/8$ | 1.811 |
| 1 | $1,4,7$ | $(1,2,1)/4$ | 1.500 |
| 2 | $2,5,8$ | $(1,2,1)/4$ | 1.500 |

In general, put $d_0=n$ and $d_j=n-1$ for $j>0$. In this construction the conditional law in row $j$ is $b_{d_j}$. If the row probabilities are $w_j$, this construction gives $H(S)=H(w)+\sum_j w_j h_{d_j}$. The first term rewards spreading probability across the rows. The second favors row zero because it has an extra coin. The exact trade-off follows by writing the expression as $\log Z_{n,r}-D(w\Vert w^*)$, where

$$
w^*_j=\frac{A_{d_j}}{Z_{n,r}},\qquad
D(p\Vert q)=\sum_{x:p_x>0}p_x\log\frac{p_x}{q_x}.
$$

We use the usual value $+\infty$ if $q$ vanishes on a point charged by $p$. Relative entropy is nonnegative, with equality precisely at $p=q$. Thus the best row weights in this construction are $w^*$. Splitting $w^*_0$ equally between the endpoints gives the distinguished input

$$
f_{n,r}(0)=f_{n,r}(r)=\frac{A_n}{2Z_{n,r}},\qquad
f_{n,r}(j)=\frac{A_{n-1}}{Z_{n,r}}\quad(0<j<r).
\tag{2}
$$

We have proved $M_{n,r}\ge\log Z_{n,r}$. We call the system consisting of (2) and $n-1$ fair endpoint inputs the *candidate*. For the four-symbol example $w_0^*\approx0.3829$, so the distinguished input assigns about $0.1914$ to each endpoint. This explains why its endpoints are less likely than either interior symbol even though row zero gets the largest share.

### 1.2. What can go wrong in a single row?

For an arbitrary input system write $w_j=\Pr(J=j)$ and let $P_j$ be the law of $K$ conditional on $J=j$. Subtracting the candidate value from the chain rule $H(S)=H(J)+H(K\mid J)$ gives

$$
H(S)-\log Z_{n,r}
=\sum_j w_j\bigl[H(P_j)-h_{d_j}\bigr]-D(w\Vert w^*).
$$

A row of probability zero contributes zero throughout. It would suffice to show that every bracket is nonpositive. This tempting assertion already fails in the four-symbol example.

**Example 1 (a row with too much entropy).** Take $X_1,X_2$ uniform on $\{0,2\}$ and let $X_3$ take $1,2,3$ with probabilities $2/5,1/5,2/5$. The first two inputs sum to $0,2,4$ with probabilities $1/4,1/2,1/4$. Consequently the sums $1,4,7$ each have probability $1/10$. Given residue 1 they are equiprobable. This row has $\log_2 3$ bits, strictly more than the $1.5$ bits of the candidate row. There is a further surprise. Its conditional variance in quotient units is $2/3$, also larger than the candidate's $1/2$.

The other rows in this example both have just the two positive probabilities $1/7$ and $6/7$ after conditioning. Their entropies are only $0.592$ bits apiece. Can a row gain entropy without forcing the other rows to lose at least as much, or paying for the gain with uneven row weights? We approach this question by controlling the average conditional variance and the cost of uneven row probabilities. Under exactly uniform residues the resulting variance bound is sharp for every $n,r$ (Proposition 3.3).

### 1.3. Results

<a name="theorem-1-1"></a>

**Theorem 1.1 (eventual exactness).** There is an absolute constant $C>0$ such that, whenever $n\ge C r^8$,

$$
M_{n,r}=\log Z_{n,r}.
$$

Every maximizing system consists of the input (2) and $n-1$ fair endpoint inputs, in some order.

Thus, for any fixed alphabet, only finitely many numbers of summands remain outside the theorem. The proof gives a sufficient growth condition. We have not sought a practical threshold or an optimal exponent.

<a name="theorem-1-2"></a>

**Theorem 1.2 (uniform approximation and stability).** There is an absolute constant $C>0$ such that, for all $n,r\ge2$,

$$
0\le M_{n,r}-\log Z_{n,r}\le C n^{-41/40}.
\tag{3}
$$

In particular, uniformly in $r$,

$$
M_{n,r}=\log r+\tfrac12\log(\pi e n/2)-\frac{1-1/r}{2n}+O(n^{-41/40}).
$$

Write $U_i=X_i/r$, let $e$ be the fair law on $\{0,1\}$, and write $f^*_{n,r}$ for (2) rescaled to $[0,1]$. If $H(S)\ge\log Z_{n,r}$, one can choose an index $*$ so that the following three bounds hold simultaneously.

$$
\begin{aligned}
\sum_{i\ne *}\mathbb E\min(U_i,1-U_i)&\le Cn^{-1/80},\\
W_1(\mathcal L(U_*),f^*_{n,r})&\le Cn^{-1/80},\\
\sum_{i\ne *}W_1(\mathcal L(U_i),e)^2&\le Cn^{-1/40}.
\end{aligned}
\tag{4}
$$

Here $W_1(P,Q)$ is the least expected distance $\mathbb E|X-Y|$ among joint laws with marginals $P,Q$. The constant can be chosen the same in (3) and (4).

The first line of (4) controls a sum over $n-1$ inputs. The second locates the input that spreads the mass across residues. The last controls biases that the first line cannot detect. An input concentrated at 0, for example, has zero distance to the nearest endpoint and distance $1/2$ to the fair endpoint law. The theorem allows $r$ to grow arbitrarily fast with $n$.

There is another natural way to measure how much information addition loses. Run the experiment twice, independently, and ask how often the observed sums agree. For an output with law $p$ this probability is $\sum_s p_s^2$. Its negative logarithm is the Rényi entropy of order two. For this criterion we obtain an exact answer at every alphabet size and number of summands.

<a name="theorem-1-3"></a>

**Theorem 1.3 (minimum collision probability).** If $S'$ is an independent copy of $S$, then for every $n,r\ge2$,

$$
\min\Pr(S=S')=
\frac{\binom{2n-2}{n-1}}{4^{n-1}}
\frac{2n-1}{r(2n-1)+1}.
\tag{5}
$$

The minimizer is unique up to permutation. Again $n-1$ inputs are fair on $\{0,r\}$. The remaining law assigns $n/[r(2n-1)+1]$ to each endpoint and $(2n-1)/[r(2n-1)+1]$ to each interior symbol.

At $n=r=3$ the last input now has probabilities $(3,5,5,3)/16$. The output weights at $0,\ldots,9$ are $(3,5,5,9,10,10,9,5,5,3)/64$. Squaring and adding gives $15/128$. The two entropy criteria select the same roles for the three inputs but slightly different probabilities for the third.

### 1.4. Earlier work and a guide to the proofs

The binary alphabet is the classical fair-coin maximum of Shepp and Olkin and of Mateev [3, 8]. Kovačević [1, Theorems 2.1 and 2.3] gave the candidate above and proved its optimality when at most two inputs may use interior symbols. His ternary theorem [2] allows arbitrarily many inputs on $\{0,1,2\}$. It uses real zeros of the polynomials obtained by separating even and odd coefficients. His Example 1 shows what obstructs this argument at the next alphabet size. Our Example 1 exhibits failure of the proposed entropy comparison itself for an individual row. The concentration argument of Ordentlich [5] and Yu [6] for continuous symmetric inputs is a starting point for our treatment of atoms at the boundaries between rows.

The proofs share a short rounding argument in Section 2. A reader interested in collisions can go from Lemma 2.2 and Proposition 2.4 directly to Section 7. For Shannon entropy, the main steps are these.

- **Find one input.** In Section 3 we compare conditional variance before and after symmetrizing all inputs. This forces the total probability of an interior choice, summed over all but one input, below a fixed constant.
- **Exploit the grid.** In Section 4 we temporarily make that one input uniform modulo $r$. Averaging over a uniform residue turns the effect of changing an input into a count of crossed integer boundaries.
- **Prove strictness.** Section 5 computes the cost of a single interior choice. Almost all rows cancel to first order. Two exceptional rows give a strict loss of order $1/(rn)$, enough to exclude even arbitrarily rare interior choices.
- **Allow a finer grid.** Section 6 returns to the variance comparison and keeps only low Fourier frequencies. This gives the first correction to the maximum entropy and the stability estimates even when $r$ is too large for the exact argument.

Section 6.5 uses stability to prove that, for large $n$ and any $r$, at most two inputs of a maximizing system can have full support. Section 7 also treats two uses of the channel. Section 8 bounds the gap for three summands, relates finite alphabets to the continuous problem and solves two continuous cases under a uniformity condition.

## 2. What the residue reveals

Write $T=S/r$, so that $T=K+Y$ with $K=\lfloor T\rfloor$ and $Y=\{T\}=J/r$. Once the row is known, the randomness still visible in $T$ is exactly that of the integer $K$. Denote the law of $J$ by $w$ and the uniform law on the $r$ residues by $u$. We also regard these as laws of points $j/r$ on the unit circle, where 0 and 1 are identified. Put $\delta=\|w-u\|_{\rm TV}=\frac12\sum_j|w_j-1/r|$.

We call an input system *competitive* if $H(S)\ge\log Z_{n,r}$. This includes every maximizer. Constants denoted by $C$ or implicit in $O(\cdot)$ are absolute throughout the main proofs and may change between occurrences.

### 2.1. A variance bound forced by high entropy

Every random variable in $[0,1]$ has variance at most $1/4$. For a single normalized input with mean $\mu_i$, the deficit has a useful exact decomposition,

$$
\frac14-\operatorname{Var}U_i
=\mathbb E[U_i(1-U_i)]+(\mu_i-1/2)^2.
$$

An input supported on the endpoints pays nothing in the first term, however biased its coin. An input of mean $1/2$ pays nothing in the second term, however much probability it places in the interior. For the sum there is a third cost. Learning the residue may already predict part of the sum, leaving less variation in a row. Define $g(x)=x(1-x)$ on $[0,1]$ and put

$$
\begin{aligned}
A&=\sum_i\mathbb E g(U_i),\qquad
B=\sum_i(\mu_i-1/2)^2,\qquad
V=\operatorname{Var}(\mathbb E[T\mid J]),\\
L&=\frac n4-\mathbb E\operatorname{Var}(T\mid J)=A+B+V .
\end{aligned}
\tag{6}
$$

The last equality uses independence and the law of total variance. At the candidate, the row variance is $n/4$ in row zero and $(n-1)/4$ elsewhere. Thus its $L$ is $(1-w_0^*)/4$. If the row masses were uniform, this cost would be $c_r=(1-1/r)/4$.

**Lemma 2.1 (entropy budget).** Any competitive system satisfies

$$
nD(w\Vert u)+2L\le 2c_r+C/n .
\tag{7}
$$

*Proof.* We need the entropy of an integer law with a given variance to accuracy better than $1/n$. Adding a uniform noise of width one before applying the Gaussian entropy bound adds variance $1/12$. At our scale that would change the term we want to identify. We compare directly with a probability law on the integers.

Fix a row $j$, write $m_j=\mathbb E[K\mid J=j]$, and take $v=n/4$. Use the reference mass proportional to $\exp[-(k-m_j)^2/(2v)]$ on all of $\mathbb Z$. Its normalizing sum, by Poisson summation for the Gaussian, is

$$
\sqrt{2\pi v}\left(1+2\sum_{\ell\ge1}e^{-2\pi^2v\ell^2}\cos(2\pi\ell m_j)\right).
$$

The expression in parentheses differs from 1 by $O(e^{-c n})$ uniformly in the center. Relative entropy against the reference law bounds $H(P_j)$ by the log normalizer plus $\operatorname{Var}(K\mid J=j)/(2v)$. Average in $j$ and use $H(w)=\log r-D(w\Vert u)$. With $G_n=\tfrac12\log(\pi e n/2)$ we obtain

$$
H(S)\le\log r+G_n-\frac{2L}{n}-D(w\Vert u)+O(e^{-c n}).
\tag{8}
$$

For the fair binomial, $h_d=G_d+O(d^{-2})$ [7]. We give the short moment calculation in Appendix A. In particular $h_{n-1}=G_n-1/(2n)+O(n^{-2})$. Factoring $r e^{G_n}$ out of (1) now gives

$$
\log Z_{n,r}=\log r+G_n-\frac{2c_r}{n}+O(n^{-2}).
$$

The error is uniform because the two expansions are averaged with weights $1/r$ and $1-1/r$ before taking the logarithm. Compare with (8) and multiply by $n$. ∎

Two consequences will recur. First, $A+B+V=O(1)$ even though $n$ can be large. Second, by Pinsker's inequality $2\delta^2\le D(w\Vert u)$, so $\delta=O(n^{-1/2})$. A competitive system must populate the rows almost uniformly. We still have to discover *which inputs* populate them.

### 2.2. Fair signs and the cost of landing on a boundary

Here is the only concentration estimate needed for the symmetric part of the argument. A function on $\{0,\ldots,d\}$ is called center-increasing if it is symmetric about $d/2$ and its values do not decrease on the way to the center.

**Lemma 2.2 (symmetric rounding).** Suppose the $U_i$ are independent, supported in $[0,1]$ and symmetric about $1/2$. If $T$ avoids the integers almost surely, then for every center-increasing $\psi$ on $\{0,\ldots,n-1\}$,

$$
\mathbb E\psi(\lfloor T\rfloor)\ge\mathbb E\psi(B_{n-1}).
\tag{9}
$$

In the grid model we allow atoms at integers, with $d_j$ as in Section 1.1. Write $R=K-d_J/2$. Then

$$
D_{\rm rnd}:=\mathbb E[d_J/4-R^2]\ge0 .
\tag{10}
$$

*Proof.* Condition on the distances of the inputs from $1/2$. Then $2T-n=\sum_i a_i\varepsilon_i$ with independent fair signs and fixed $a_i\in[0,1]$. A sign of weight zero is harmless. We include a proof of the sharp sign comparison used in the concentration argument [5, 6].

For each nonnegative integer $t$ of the same parity as $n$,

$$
\Pr\!\left(\sum_{i=1}^n a_i\varepsilon_i>t\right)
\le \Pr\!\left(\sum_{i=1}^{n-1}\varepsilon_i>t\right).
$$

Induct on $n$. For $n=1$ the left side is zero. At $t=0$, symmetry bounds it by $1/2$, and on the right an odd number of signs cannot tie. For $t\ge1$ we may assume the largest weight is positive. Divide all the weights by that largest weight. This can only enlarge the event, and one weight is now 1. Condition on its sign. The two thresholds for the remaining $n-1$ signs are $t-1$ and $t+1$, both nonnegative with the required parity. Apply the induction hypothesis to each half, then restore one fair sign on the right. This proves the comparison.

Taking $t=n-2j$, $1\le j\le\lfloor n/2\rfloor$, compares the probabilities of the upper bins $\lfloor T\rfloor\ge n-j$. The strict inequality counts these bins exactly when $T$ avoids integers. On the right the parity gives $B_{n-1}\ge n-j$. Symmetry also compares the lower tails. Subtracting the two tails compares the probabilities of every central interval. Every center-increasing test is a constant plus a nonnegative combination of the indicators of those intervals. Averaging over the fixed distances proves (9). The same tail estimate follows from the diameter theorem for the discrete cube [4].

It remains to handle exact hits on a boundary. Fix the distances from $1/2$ again. If every input takes endpoints then $K$ has law $b_n$ and (10) is an equality. Otherwise choose an input whose two values are interior. Add to it a symmetric continuous perturbation small enough to preserve the interval and to keep every noninteger total in its original bin. The conditional support before perturbation is finite.

At an integer $k$ the new quotient is $k-1$ or $k$ with equal probabilities. Set $q_d(k)=(k-d/2)^2-d/4$. A direct calculation gives

$$
\tfrac12\bigl[q_{n-1}(k-1)+q_{n-1}(k)\bigr]=q_n(k)+\tfrac12 .
$$

Thus the perturbation increases the expected quadratic test by exactly half the probability of a boundary hit in this conditional experiment. Its new expectation is at most zero by (9) applied to $-q_{n-1}$. The old one is therefore at most zero too. Average over the distances to obtain (10). ∎

The change of row length accounts for this extra half. At an integer, the center moves from $(n-1)/2$ to $n/2$ and the reference variance increases from $(n-1)/4$ to $n/4$. The equal split across neighboring bins contributes $1/4$ of variance, and the change in the reference variance supplies the other $1/4$.

### 2.3. Detecting two inputs that both fill gaps

There are two ways to turn the inputs into an integer total while preserving the conditional mean. Given the input values, round each $U_i$ independently to 1 with probability $U_i$ and to 0 otherwise. The sum of the rounded values has conditional mean $T$ and conditional variance $\sum_i g(U_i)$. Alternatively, add first. Round $T=K+Y$ to $K+1$ with probability $Y$ and to $K$ otherwise. The conditional mean is still $T$, while the conditional variance is $g(Y)$.

The excess variance of rounding separately detects whether several inputs are contributing fractional parts. For any $x,y\in[0,1]$,

$$
g(x)+g(y)-g(\{x+y\})=
\begin{cases}
2xy,&x+y\le1,\\
2(1-x)(1-y),&x+y\ge1 .
\end{cases}
$$

In particular the loss is strictly positive if both inputs are interior. At $x=y=1/2$ their sum has fractional part zero and the entire cost $g(x)+g(y)=1/2$ disappears.

**Lemma 2.3 (loss under addition modulo one).** Define

$$
W=A-\mathbb E g(Y),\qquad s_I=\sum_{i\in I}\mathbb E g(U_i).
$$

Then $W\ge0$, with equality exactly when at most one input assigns positive probability to the interior. For every partition $I,I^c$,

$$
W\ge 2(s_I-W)_+(s_{I^c}-W)_+,\qquad z_+=\max(z,0).
\tag{11}
$$

If $A\ge1/10$ and $W$ is sufficiently small, one index $*$ satisfies $\sum_{i\ne *}\mathbb E g(U_i)\le C W$.

*Proof.* The loss for a pair is $2\min(xy,(1-x)(1-y))\ge2g(x)g(y)$. Add the inputs in any order and telescope. If two inputs can be interior, add those first. Independence gives a positive expected loss. If at most one can be interior, both rounding procedures have the same conditional law.

Next add the two groups separately. Their internal losses are nonnegative and sum to at most $W$. Thus the fractional part from group $I$ has expected $g$ at least $(s_I-W)_+$, and likewise for $I^c$. The two groups are independent, so applying the pair inequality to their fractional parts proves (11).

Suppose no index contributes more than $A/2$. Accumulate indices until their contribution first reaches $A/4$. This group and its complement both contribute at least $A/4$, forcing $W\ge2(A/4-W)_+^2$. This is impossible for small $W$ when $A\ge1/10$. A single index therefore contributes more than $A/2$. Apply (11) to it and its complement to get

$$
s_{\{*\}^c}\le W+\frac{W}{2(A/2-W)} .
$$

This proves the claim. ∎

### 2.4. What symmetry already proves

The rounding lemma also gives a complete Shannon result under a symmetry hypothesis. This illustrates how information from different rows can be combined even when their probabilities are prescribed.

<a name="proposition-2-4"></a>

**Proposition 2.4 (fixed row probabilities).** Suppose at least $n-1$ inputs are symmetric about $r/2$. For output law $p$ with residue law $w$ put $q_w(kr+j)=w_j b_{d_j}(k)$. Then

$$
H(p)+D(p\Vert q_w)\le H(w)+\sum_j w_j h_{d_j}.
$$

The right side is the exact maximum at fixed $w$. The maximizing output is unique.

*Proof.* Use the score $\psi_d(k)=\log b_d(k)+h_d$ on $0\le k\le d$. Its expectation under $b_d$ is zero. We show that the actual expected score $\mathbb E\psi_{d_J}(K)$ is nonnegative. Reflection of the exceptional input reflects the entire output in distribution, since the other inputs are symmetric. The score is unchanged under this reflection. We may therefore symmetrize that last input when computing this expectation.

Condition on the distances used in Lemma 2.2. For all endpoints the assertion is immediate. In every other case use the same small perturbation. The score is center-increasing, and at an integer $1\le k\le n-1$,

$$
\psi_n(k)\ge \tfrac12\bigl[\psi_{n-1}(k-1)+\psi_{n-1}(k)\bigr].
$$

Indeed $b_n(k)$ is the average of the two adjacent masses, $\log$ is concave, and $h_n\ge h_{n-1}$ because adding an independent coin mixes two translates. The original expected score is at least the perturbed one, which is nonnegative by (9). Expanding $-\sum_s p_s\log q_w(s)=H(p)+D(p\Vert q_w)$ now gives the inequality. The construction in Section 1.1 realizes $q_w$ for every $w$, and equality in the entropy maximum forces $D(p\Vert q_w)=0$. ∎

In Section 7 a second choice of score will turn the same boundary comparison into a proof of the collision theorem. For unrestricted Shannon entropy, the obstacle is that symmetrizing inputs can actually decrease entropy.

### 2.5. How much can convex comparisons prove?

Here is a way to see the obstacle in the unrestricted problem. Suppose for the moment that $\mathbb ET=n/2$. For every convex function $f$ on $[0,n]$ we have

$$
\mathbb E f(T)\le\mathbb E f(B_n).
$$

Indeed, the graph of a convex function lies below the chord joining the two endpoints of each unit interval. With the other inputs fixed, we can therefore replace input $i$ by a coin of mean $\mu_i$ without decreasing the expectation. Now consider two coins with biases $p,q$ and a fixed subtotal $k$ from the others. The conditional expectation is

$$
f(k)+(p+q)[f(k+1)-f(k)]+pq[f(k+2)-2f(k+1)+f(k)].
$$

Replacing $p,q$ by their average preserves the linear term and increases $pq$. The last bracket is nonnegative. Repeatedly average the largest and smallest biases. Each step decreases the sum of squared deviations from their common mean by half the squared range, so the range tends to zero. Here the common mean is $1/2$.

This argument gives a whole family of necessary conditions on an output law. How much do they tell us about entropy? Let $\mathcal R(t)$ denote rounding $t$ randomly to its neighboring integers with mean $t$, as in Section 2.3. Integers are left unchanged. An especially simple way to pass all the convex tests is to have $\mathcal R(T)$ distributed exactly as $B_n$, by conditional Jensen's inequality.

<a name="proposition-2-5"></a>

**Proposition 2.5 (a limitation of convex comparisons).** Among sums of independent inputs, the condition $\mathcal R(T)\sim B_n$ forces $n-1$ inputs to be fair endpoint coins and the remaining input to have mean $1/2$. In particular $H(T)\le\log Z_{n,r}$.

Yet for every $n,r\ge2$ other than $n=r=2$ there is a symmetric law on the same grid with $\mathcal R(T)\sim B_n$ and $H(T)>\log Z_{n,r}$. For $n=r=2$ the convex tests alone imply the sharp entropy bound.

*Proof.* For an independent sum, the variance after rounding is

$$
\operatorname{Var}\mathcal R(T)=\operatorname{Var} T+\mathbb E g(Y)
=\frac n4-B-W.
$$

Thus the variance of $B_n$ forces both $B=0$ and $W=0$. The first condition fixes each mean at $1/2$. The second says that at most one input can use the interior, by Lemma 2.3. Proposition 2.4 gives the entropy bound. Conversely, with these input laws only one input needs rounding, and rounding it gives the missing fair coin.

To see what goes wrong without independence, let $q^*$ be the candidate law of $T$. In its first unit interval take $t=(r-1)/r$. Move a small mass $\varepsilon$ to $t$, removing $(1-t)\varepsilon$ from 0 and $t\varepsilon$ from 1. Rounding returns exactly what we took from each integer. For the example in Figure 1 this takes one part from the sum 0 and two parts from the sum 3, and puts all three parts at the sum 2. The entropy derivative at $\varepsilon=0$ is

$$
(1-t)\log q^*(0)+t\log q^*(1)-\log q^*(t)
=t\log n-\log 2+h_n-h_{n-1},
$$

because $q^*(1)/q^*(0)=n$ and $q^*(t)/q^*(0)=2A_{n-1}/A_n$. For $n\ge4$ the derivative is positive since $t\ge1/2$ and mixing the two distinct translates of $B_{n-1}$ strictly increases entropy. For $n=3$ it is at least $\tfrac14\log(4/3)>0$. For $n=2$ it is $(t-1/2)\log 2$. This proves strict improvement in every claimed case. Averaging the modified law with its reflection about $n/2$ preserves its rounded law and can only increase its entropy.

Finally, when $n=r=2$ the candidate satisfies $-\log q^*(x)=c+(\log 2)|x-1|$ on the grid for a constant $c$. This score is convex and affine between consecutive integers. Its expectation under $B_2$ therefore equals its expectation under $q^*$, which is $\log Z_{2,2}$. For any law passing all the convex tests, entropy is bounded by the expected score and hence by this same number. ∎

The construction changes only three probabilities before reflection. It explains why the proof has to retain information about how the inputs combine, even when the mean is already correct. Section 8.1 computes the best entropy allowed by all the convex tests for three summands.

## 3. Finding the input that determines the residue

Replace each input independently by a mixture of its own law and its reflection, with equal weights. A tilde refers to this new system. It is important that each coordinate uses its own independent coin for this operation. The interior probabilities $t_i=\Pr(0<U_i<1)$ and the quantity $A$ in (6) are preserved.

**Example 2 (reflection can decrease Shannon entropy).** On $\{0,1,2,3\}$ take the two independent input laws $(1,8,11,0)/20$ and its reversal. The sum has law

$$
p=(0,11,96,186,96,11,0)/400 .
$$

Reflection averaging changes both inputs to $(1,19,19,1)/40$. Their sum now has law

$$
\widetilde p=(1,38,399,724,399,38,1)/1600 .
$$

Direct substitution gives $H(p)-H(\widetilde p)=0.0003600180\ldots$ nats. The sign can be checked with integers. With $a_s=1600p_s$ and $b_s=1600\widetilde p_s$, one has $\prod_s a_s^{a_s}<\prod_s b_s^{b_s}$, taking $0^0=1$.

We will use reflection on the quantity $L$ instead. To see why, take two independent copies of the experiment. If we condition both copies to lie in the same specified row, the mean square of their difference is twice the row variance. Fourier orthogonality selects pairs in the same row. The only complication is that row $j$ is then sampled with weight proportional to $w_j^2$.

### 3.1. Comparing conditional variances by reflection

**Lemma 3.1 (finite-grid reflection estimate).** For inputs satisfying (7),

$$
L\ge\widetilde L-C r^3\delta .
\tag{12}
$$

When $w=u$, the bound $L\ge\widetilde L$ holds for every input system, without any entropy hypothesis.

*Proof.* We first identify the coefficient that measures variance and explain the uniform case. We then control the two errors that enter when the residue law is only approximately uniform.

**Step 1. Select pairs in the same row.** Let $\phi(z)=\mathbb E e^{izT}$, and let $(T',J')$ be an independent copy of $(T,J)$. Define near zero

$$
F(z)=\frac{\sum_{k=0}^{r-1}\phi(2\pi k+z)\phi(-2\pi k-z)}
              {\cos^{2n}(z/2)},\qquad \Delta(z)=F(z)-\widetilde F(z).
$$

The denominator is the characteristic function of the difference of two independent fair binomial counts. Dividing by it measures the row variance relative to the reference value $n/4$.

The sum over $k$ of $e^{2\pi i k(T-T')}$ is $r$ if $J=J'$ and zero otherwise. Thus the numerator is exactly

$$
r\sum_j w_j^2\,\mathbb E[e^{iz(T-T')}\mid J=J'=j].
$$

The conditional difference is symmetric and its variance is $2\sigma_j^2$, where $\sigma_j^2=\operatorname{Var}(T\mid J=j)$. Its characteristic function starts with $1-\sigma_j^2z^2$. The reciprocal of our denominator starts with $1+nz^2/4$. Thus $F$ is even. Writing $[z^2]$ for the coefficient of $z^2$ at zero gives

$$
[z^2]F=r\sum_j w_j^2(n/4-\sigma_j^2).
$$

For real frequencies, centering an input at $1/2$ and averaging with its reflection replaces its characteristic function by its real part. Independence therefore gives $|\widetilde\phi(t)|\le|\phi(t)|$ for real $t$. It follows that $\Delta(z)\ge0$ for real $z$ near zero. At a nonconstant grid frequency,

$$
|\widetilde\phi(2\pi k)|\le|\phi(2\pi k)|
=\left|\sum_j(w_j-1/r)e^{2\pi i k j/r}\right|\le2\delta .
$$

In particular, uniformity of $w$ implies uniformity of $\widetilde w$. In that case $rw_j^2=w_j$ on every row, $\Delta(0)=0$, and $[z^2]\Delta=L-\widetilde L$. Nonnegativity at a real minimum at zero proves the exact comparison.

**Step 2. Correct the row weights.** The two-copy calculation weights row $j$ by $rw_j^2$ instead of $w_j$. To control this change, we need a bound independent of $n$ on the typical size of $n/4-\sigma_j^2$ for fixed $r$. Let $a_i$ be the conditional probability of $U_i=1$ given that $U_i$ is an endpoint, taking $a_i=1/2$ if this event is empty. On an interior grid point $g\ge1/(2r)$, and $|a_i-\mu_i|\le t_i$. From (7),

$$
\sum_i t_i=O(r),\qquad
\sum_i(a_i-1/2)^2\le2B+2\sum_i t_i^2=O(r).
$$

Reveal all the individual residues $Y_i=X_i\bmod r$. This reveals each interior input exactly. The remaining inputs are independent endpoint coins. If $M$ counts the interior choices, the conditional mean of $T$ differs from $\sum_i a_i$ by at most $M$. The conditional variance is $\sum_{i:Y_i=0}a_i(1-a_i)$. Applying total variance within each row, then averaging, gives

$$
\begin{aligned}
\sum_j w_j|n/4-\sigma_j^2|
&\le \sum_i(a_i-1/2)^2+\mathbb E[M/4+M^2]\\
&=O(r^2).
\end{aligned}
$$

Indeed, the missing coins cost at most $M/4$ and the variation of the conditional means costs at most the conditional second moment of $M$. The indicators defining $M$ are independent, so $\mathbb E M^2\le\mathbb E M+(\mathbb E M)^2$. The reflected system has the same $t_i$ and fair endpoint coins, hence obeys the same bound.

We have $\max_j|rw_j-1|\le r\delta$. Fourier inversion and the preceding frequency estimate give $\max_j|\widetilde w_j-1/r|\le2\delta$. Therefore

$$
\bigl|[z^2]\Delta-(L-\widetilde L)\bigr|\le C r^3\delta .
$$

**Step 3. Control the curvature near zero.** For a nonuniform residue law the constant term may be positive. The nonconstant frequencies give $0\le \Delta(0)\le4r\delta^2$. We show that the quadratic coefficient cannot be very negative by bounding the fourth-order remainder on a small disk.

Write $\phi_i(z)=\mathbb E e^{izU_i}$. Independence makes each frequency term of $F$ the product, over $i$, of the factors

$$
P_{ik}(z)=\frac{\phi_i(2\pi k+z)\phi_i(-2\pi k-z)}{\cos^2(z/2)}.
$$

If input $i$ were its endpoint coin of bias $a_i$, this factor would be $1+(2a_i-1)^2\tan^2(z/2)$. Replacing the actual input by that coin moves total variation distance $t_i$. On $|z|\le1/2$, the difference of the derivatives of the two factors is $O(t_i)$, uniformly in $k$. To see this, differentiate the exponentials inside the expectation. Each derivative introduces a variable of modulus at most one, the exponentials have modulus at most $e^{1/2}$, and the denominator stays away from zero. Since $|P_{ik}(0)|\le1$, integration along the segment from 0 to $z$ yields

$$
|P_{ik}(z)|\le1+C t_i|z|+C(a_i-1/2)^2 |z|^2 .
$$

Take $R_0=1/[4(1+r)]$. The two sums in Step 2 and $1+x\le e^x$ bound $\prod_i|P_{ik}(z)|$ by an absolute constant on $|z|\le R_0$. This is where dividing by the fair-coin factor matters. A bound by a fixed constant greater than one for each input would grow exponentially in $n$.

There are $r$ frequencies, and the same argument applies after reflection. Hence $|\Delta(z)|\le Cr$ on this disk. By evenness and Cauchy's coefficient estimates, for $|z|\le R_0/2$,

$$
\Delta(z)=\Delta(0)+d_2 z^2+O\bigl(r|z/R_0|^4\bigr).
$$

For $\delta>0$, choose the real point $z=R_0\sqrt{\delta}/2$. The remainder and the constant term are both $O(r\delta^2)$. Since $\Delta(z)\ge0$, division by $z^2$ gives $d_2\ge-Cr\delta/R_0^2\ge-Cr^3\delta$. Combining this with Step 2 proves (12). ∎

### 3.2. How close to the endpoints must the other inputs be?

**Lemma 3.2 (localization of the interior mass).** For $n\ge C_0 r^8$ with a sufficiently large absolute $C_0$, any competitive system has an index $*$ such that

$$
\tau:=\sum_{i\ne *}t_i\le 1/4,\qquad \delta\le C r^3/n.
\tag{13}
$$

*Proof.* Work first with the reflected system. Let $R=\widetilde K-d_{\widetilde J}/2$ and evaluate $D_{\rm rnd}$ from (10) there. By total variance in the rows,

$$
\widetilde L=\frac{1-\widetilde w_0}{4}+\Gamma,\qquad
\Gamma=D_{\rm rnd}+\mathbb E\!\left[(\mathbb E[R\mid\widetilde J])^2\right]\ge0 .
\tag{14}
$$

Each nonzero row has one fewer coin. The first term is the corresponding average loss of variance. The two terms of $\Gamma$ measure the loss in rounding and the distance of each conditional mean from the center of its row.

Use (12), $|\widetilde w_0-1/r|\le2\delta$ and (7). Since $D(w\Vert u)\ge2\delta^2$, we get

$$
n\delta^2+\Gamma\le C(r^3\delta+1/n).
$$

Absorbing half of $n\delta^2$ on the right by completing the square yields $\delta=O(r^3/n)$ and $\Gamma=O(r^6/n)$.

To turn this information about the output into information about the inputs, define a centered residue function on the grid by

$$
\chi_r(0)=0,\qquad \chi_r(j/r)=j/r-1/2\quad(1\le j<r).
$$

The special value at zero is forced by the longer row there. Indeed,

$$
\widetilde T-n/2=R+\chi_r(\widetilde Y),\qquad
g(y)+\chi_r(y)^2=\tfrac14\mathbf{1}_{\{y\ne0\}} .
$$

Expand the square of the first identity and use $\mathbb E(\widetilde T-n/2)^2=n/4-A$. The second identity cancels the residue-only term and gives

$$
A-\mathbb E g(\widetilde Y)=D_{\rm rnd}-2\mathbb E[R \chi_r(\widetilde Y)]
\le \Gamma+\sqrt\Gamma .
$$

For the inequality, condition the cross term on $\widetilde J$ and apply Cauchy–Schwarz with $|\chi_r|\le1/2$. This is the link to the splitting loss $W$ in Lemma 2.3.

Returning to the original inputs changes the expectation of $g$ by at most $O(r\delta)$ by the pointwise bounds on $w,\widetilde w$. Also $\mathbb E_u g=(1-r^{-2})/6\ge1/8$. Hence in the stated range $A\ge\mathbb E g(Y)\ge1/10$ and

$$
0\le W\le C\left(\frac{r^6}{n}+\frac{r^3}{\sqrt n}+\frac{r^4}{n}\right)
\le C'\frac{r^3}{\sqrt n}.
$$

Lemma 2.3 puts all but $O(W)$ of the cost $A$ on one index. Every interior choice costs at least $1/(2r)$, so $\tau\le C r^4/\sqrt n$. Taking $C_0$ large gives (13). ∎

The exponent 8 now has a specific origin. The variance comparison costs $r^3/\sqrt n$ after taking a square root, and resolving one grid step costs another factor $r$. We need $r^4/\sqrt n$ to be small. Section 6 avoids the last conversion when only distances to the endpoints are needed.

### 3.3. An exact result for uniform residues

Uniformity of the sum modulo $r$ need not come from a single uniform input. Modulo 8, for example, one summand uniform on $\{0,2,4,6\}$ and another uniform on $\{0,1\}$ give a uniform sum. The next result distinguishes such a factorization from one that preserves the largest possible variance within rows.

<a name="proposition-3-3"></a>

**Proposition 3.3 (sharp conditional variance).** For all $n,r\ge2$, if $J$ is uniform, then

$$
\mathbb E\operatorname{Var}(K\mid J)\le\frac{n-1+1/r}{4}.
$$

Equality holds precisely when $n-1$ inputs are fair endpoint inputs and the remaining input has weight $1/r$ on each interior symbol and $1/(2r)$ on each endpoint, up to permutation.

*Proof.* The exact part of Lemma 3.1 and (14) give $L\ge\widetilde L=c_r+\Gamma$. Equality forces $\Gamma=0$. The cross-term estimate in the proof of Lemma 3.2 then gives $W=0$, since $w=\widetilde w=u$. By Lemma 2.3 only one input can use the interior. Uniformity fixes its residue masses. The conditional quotient is now a sum of $n-1$ coins in every nonzero row and $n$ coins in row zero. A coin has variance $1/4$ only at fairness. Thus equality requires all these coins to be fair and is attained exactly as stated. ∎

## 4. A uniform residue turns variance into a count

Fix the index $*$ found in Lemma 3.2. Call the other $n-1$ inputs ordinary. Let $\rho$ be the residue law of $X_*$, and let $a$ be its conditional probability of $r$ given residue zero. Write $\pi$ for the law of the ordinary sum modulo $r$, so $w=\rho*\pi$ on the cyclic group. Recall that $a_i$ denotes an ordinary input's conditional probability of $r$ at residue zero.

The special feature of a uniform $\rho$ is that conditioning on $J$ then leaves the entire joint law of the ordinary inputs unchanged. Whatever values the ordinary inputs take, exactly one residue of $X_*$ gives the requested row, always with probability $1/r$. This lets us apply a variance inequality for independent variables inside each row.

### 4.1. Replacing one ordinary symbol

**Lemma 4.1 (one exactly uniform residue).** Replace $\rho$ by $u$, keeping the endpoint split $a$ and all ordinary input laws. Write $L'$ for the deficit in (6) after this replacement. For $i\ne *$ define

$$
F_i(k)=\Pr(X_i\le k),\qquad
e_i=\frac1r\sum_{k=0}^{r-1}(F_i(k)-1/2)^2 .
$$

Then, with $\|\pi\|_2^2=\sum_j\pi_j^2$,

$$
L'\ge c_r+\sum_{i\ne *}e_i+
\frac{1-\|\pi\|_2^2}{4r}+\frac{\|\pi\|_2^2}{r}(a-1/2)^2.
\tag{15}
$$

*Proof.* Put $D=\sum_{i\ne *}X_i$. Given row $j$, the total is the first integer at least $D$ congruent to $j$ modulo $r$. If $D$ is itself in row $j$, the distinguished input may instead add another $r$ because it has residue zero. With $x=(D-j)/r$ and an independent coin $B_a$ of bias $a$, the conditional quotient therefore has law

$$
K=\lceil x\rceil+B_a\mathbf{1}_{\{x\in\mathbb Z\}} .
$$

Fix the coin. For $B_a=0$ the rounding rule is $\lceil x\rceil$, and for $B_a=1$ it is $\lfloor x\rfloor+1$. Replace $X_i$ by an independent copy $X_i'$ while holding everything else fixed. The quotient changes by at most one. As $j$ runs through all $r$ residues, exactly $|X_i-X_i'|$ rows see a change. Indeed the two ordinary totals are at most $r$ apart, so the integer cutpoints between them, with one end included, have distinct residues. The two rounding rules merely exchange which end is included.

For example, take $r=5$ and move the ordinary total from 6 to 9. For $B_a=0$ the five quotients change from $(2,1,1,1,1)$ to $(2,2,2,2,1)$. For $B_a=1$ they change from $(2,2,1,1,1)$ to $(2,2,2,2,2)$. Three entries change in either case.

For a function $F$ of independent inputs, let $F^{(i)}$ be its value after replacing input $i$ by an independent copy. The Efron–Stein inequality [9] states that

$$
\operatorname{Var}F\le \tfrac12\sum_i\mathbb E(F-F^{(i)})^2 .
$$

Apply it to the quotient with $j$ and $B_a$ fixed, then average over uniform $j$. Each squared change is either zero or one. By the count above, input $i$ contributes at most

$$
\frac{\mathbb E|X_i-X_i'|}{2r}
=\frac1r\sum_{k=0}^{r-1}F_i(k)(1-F_i(k))=\frac14-e_i .
$$

The middle equality counts the cuts $k\,|\,k+1$ separating $X_i$ and $X_i'$ in either direction. Finally average over $B_a$. In row $j$ changing the coin from 0 to 1 changes the conditional mean by $\Pr(D\bmod r=j)=\pi_j$. Its contribution to the variance is therefore $a(1-a)\pi_j^2$. In total,

$$
\mathbb E\operatorname{Var}(K\mid J)
\le\frac{n-1}{4}-\sum_{i\ne *} e_i+\frac{a(1-a)}{r}\|\pi\|_2^2.
$$

Subtracting from $n/4$ proves (15). ∎

Each nonnegative term in (15) has a separate meaning. The quantity $e_i$ vanishes exactly for a fair endpoint input. The factor $\|\pi\|_2^2$ is the probability that two independent ordinary sums have the same residue. Its deficit from one measures how much of the residue selection the ordinary inputs have taken over. The last term records the bias of the extra coin in row zero.

### 4.2. Restoring the actual residue law

**Lemma 4.2 (improved estimates).** Under the hypotheses of Lemma 3.2, increasing the absolute threshold if necessary, we have

$$
\begin{aligned}
\delta+\|\rho-u\|_{\rm TV}&=O(n^{-1}),\qquad \tau=O(r/n),\\
\sum_{i\ne *}(a_i-1/2)^2+(a-1/2)^2&=O(r/n).
\end{aligned}
\tag{16}
$$

*Proof.* There are three steps. First recover $\rho$ from $w$. Next show that the replacement in Lemma 4.1 changes $L$ by only a constant times $\|\rho-u\|_{\rm TV}$. Finally put (15) back into the entropy budget.

**Recovering the distinguished residue.** Write $\pi=(1-s)\delta_0+s\nu$, with $\delta_0$ the point mass at zero and $s=\Pr(D\bmod r\ne0)\le\tau$. Since $w-u=(\rho-u)*\pi$ and convolution by a probability contracts total variation, the reverse triangle inequality gives

$$
\delta\ge(1-2s)\epsilon,\qquad \epsilon=\|\rho-u\|_{\rm TV}.
$$

Thus $\epsilon\le2\delta$ by (13). In particular $w_j$ and $\rho_j$ lie between $1/(2r)$ and $2/r$ for all $j$, since $r\delta=O(r^4/n)$.

**Comparing conditional variances.** We claim that $|L-L'|\le C\epsilon$. The issue is the constant. A direct bound on $T$ by $n$ would cost too much. Instead, in the conditional mean of $T$ given all individual residues, subtract the fixed number $a+\sum_{i\ne *}a_i$. Call the result $R_0$. Only nonzero residues contribute to $R_0$, and so $|R_0|\le1+M$, where $M$ now counts ordinary interior choices. We have $\mathbb E M=\tau\le1/4$.

Let $z_j=\mathbb E[R_0\mathbf{1}_{\{J=j\}}]$ and denote the corresponding quantities in the modified experiment by primes. The likelihood ratio of the ordinary residue vector conditioned on $J=j$ to its unconditional law is $\rho_{j-D}/w_j\le4$, with subscripts read modulo $r$. Thus $|z_j|\le C w_j$, and likewise for the primed quantities. Couple the distinguished residues so that they disagree with probability $\epsilon$, independently of all ordinary inputs. On agreement the row and $R_0$ agree. On disagreement the sum of the absolute contributions to the two vectors is at most $2(1+M)$. Hence

$$
\sum_j |z_j-z'_j|+\sum_j|w_j-w'_j|\le C\epsilon .
$$

By the tower property,

$$
\operatorname{Var}(\mathbb E[T\mid J])
=\sum_j z_j^2/w_j-\left(\sum_j z_j\right)^2.
$$

Both partial derivatives of $(z,w)\mapsto z^2/w$ are bounded on the convex region $w>0,\ |z|\le Cw$. The preceding estimate therefore controls the change of this variance by $O(\epsilon)$, even though an individual row may be very small. The unconditional variance of $T$ also changes by $O(\epsilon)$, since only one independent input in $[0,1]$ changes. This proves the claim by (6).

**Using the entropy budget again.** Equations (7) and (15) now give $n\delta^2\le C\delta+C/n$, since $\epsilon\le2\delta$. Thus $\delta+\epsilon=O(1/n)$. Retaining the nonnegative terms in (15) yields

$$
\sum_{i\ne *}e_i\le C/n,\qquad
1-\|\pi\|_2^2\le Cr/n,\qquad
\|\pi\|_2^2(a-1/2)^2\le Cr/n .
$$

If exactly one ordinary input is interior, the ordinary residue is nonzero. By independence this event has probability at least $\sum_{i\ne *} t_i(1-\sum_{k\ne i,*}t_k)\ge\tau(1-\tau)$. Also $\pi_0\ge1-\tau$. It follows that

$$
1-\|\pi\|_2^2\ge2\pi_0(1-\pi_0)\ge2\tau(1-\tau)^2.
$$

This gives $\tau=O(r/n)$ and, since $\|\pi\|_2^2\ge\pi_0^2\ge9/16$, the estimate for $a$. Finally $F_i(0)=(1-t_i)(1-a_i)$ implies $|a_i-1/2|\le |F_i(0)-1/2|+t_i$. Squaring and summing gives at most $2r\sum e_i+2\tau^2=O(r/n)$ for the ordinary biases. ∎

## 5. Why a single interior choice is costly

We have shown that the ordinary inputs use interior symbols with total probability $O(r/n)$. This still permits an arbitrarily small improvement over the candidate. To exclude it, we need an estimate whose error goes to zero with that probability.

For a positive reference law $Q$ and actual output law $P$, the average score $\mathbb E_P[-\log Q(S)]$ equals $H(P)+D(P\Vert Q)$. It is an upper bound on entropy and is linear in $P$. This linearity lets us compare two experiments using the same reference law. In the first, each ordinary input always uses its endpoint coin of bias $a_i$. In the second, the original inputs sometimes replace these coins by interior symbols. The distinguished input keeps its actual law throughout. We call the first experiment the *endpoint comparison*. We will show that each isolated replacement lowers the expected negative log probability under the reference law. Once the endpoint comparison scores at most $\log Z_{n,r}$, any net decrease rules out a competitive system.

### 5.1. Choosing a reference law

Put $m_0=\sum_{i\ne *}a_i$, $\beta_0=(m_0+a)/n$ and $\beta_j=m_0/(n-1)$ for $j>0$. Write $b_{d,\beta}$ for the mass function of a binomial count with $d$ trials and success probability $\beta$. Define

$$
Q(kr+j)=\rho_j b_{d_j,\beta_j}(k).
\tag{17}
$$

The endpoint comparison and $Q$ have identical row probabilities and identical conditional means in each row. Matching these means avoids charging a pre-existing bias to the replacement being studied. By (16) all $\beta_j$ lie in $[1/4,3/4]$ and all $\rho_j$ are positive for a sufficiently large constant in Theorem 1.1. We use the score $-\log Q(s)$.

**Lemma 5.1 (endpoint comparison).** In the endpoint comparison, the expected score is at most $\log Z_{n,r}$.

*Proof.* In a row of length $d+1$ the quotient is a sum of $d$ independent coins, possibly with different biases. The test $k\mapsto-\log b_{d,\beta}(k)$ is convex on the integer support by the adjacent ratios of binomial masses. The averaging argument of Section 2.5 works for every fixed total bias. Replacing the coin probabilities by their common average can therefore only increase the expected score. In row $j$ this produces the count $b_{d_j,\beta_j}$. Its expected within-row score is its entropy, at most $h_{d_j}$ by the fair-coin maximum [3, 8]. Adding the row score and averaging gives $H(\rho)+\sum_j\rho_j h_{d_j}\le\log Z_{n,r}$. ∎

### 5.2. The two rows that break the cancellation

A binomial log score is nearly quadratic around its center. For a change involving a bounded number of inputs, the two quantities that matter to first order are the variance of the new quotient and the square of its displacement from the reference mean.

**Lemma 5.2 (binomial score expansion).** In the endpoint comparison fix at most three ordinary inputs to any deterministic interior symbols. Allow also the case of no replacements. Condition on the distinguished residue $\ell$. Denote the resulting quotient by $D$, its row by $j$, and set $d=d_j$ and $\beta=\beta_j$. Under (16) and $n\ge C_0r^8$,

$$
\begin{aligned}
\mathbb E[-\log b_{d,\beta}(D)]
&=G_n+\frac2n\left[\operatorname{Var}D-\frac n4+(\mathbb E D-d\beta)^2\right]\\
&\quad+O\!\left(\frac{(1+r)^2}{n^2}\right)
\end{aligned}
\tag{18}
$$

uniformly in the chosen users, their symbols and $\ell$.

For a fair reference law, write $x=k-d/2$. Stirling's formula on $|x|\le d/4$ gives

$$
\begin{aligned}
-\log b_d(k)={}&\tfrac12\log(\pi d/2)+2x^2/d\\
&+\frac{4x^4}{3d^3}-\frac{2x^2}{d^2}+\frac1{4d}+\mathcal R_d(x),\\
|\mathcal R_d(x)|\le{}&
C\left(d^{-2}+\frac{x^2}{d^3}+\frac{x^4}{d^4}+\frac{|x|^6}{d^5}\right).
\end{aligned}
\tag{19}
$$

The three corrections after $2x^2/d$ each contribute at order $1/n$ in expectation. Their leading parts are $1/(4d)$, $-1/(2d)$ and $1/(4d)$, which cancel. An error estimate of order $1/n$ alone could conceal the entire effect of one interior choice. Appendix A proves (18) and (19), including the moment bounds and the adjustment for biased coins.

*Proof of Theorem 1.1.* Fix one ordinary input $i$ to $y\in\{1,\ldots,r-1\}$. For each old row $\ell$, the new row is $j=(\ell+y)\bmod r$. The quotient loses coin $i$ and gains the carry $\mathbf{1}_{\{\ell+y\ge r\}}$. It keeps the distinguished endpoint coin exactly when $\ell=0$, whereas the reference row allows for that coin exactly when $j=0$. Thus the variance change and the new displacement from the matching mean are

$$
\begin{aligned}
\Delta\operatorname{Var}&=-a_i(1-a_i),\\
\mathbb E D-d_j\beta_j
 &=\mathbf{1}_{\{\ell+y\ge r\}}-a_i+
        a\bigl(\mathbf{1}_{\{\ell=0\}}-\mathbf{1}_{\{j=0\}}\bigr).
\end{aligned}
$$

First set $a_i=a=1/2$ to see the mechanism. In every row the lost coin removes $1/4$ of variance. In most rows the new mean is half a unit from the reference mean, and its squared displacement puts that $1/4$ straight back into (18). The following table lists every possibility.

| Old residue $\ell$ | New residue $j$ | Mean displacement | Change inside the brackets of (18) |
|:---|:---|:---:|:---:|
| $0$ | $y$ | $0$ | $-1/4$ |
| $1\le\ell<r-y$ | $\ell+y$ | $-1/2$ | $0$ |
| $r-y$ | $0$ | $0$ | $-1/4$ |
| $r-y<\ell<r$ | $\ell+y-r$ | $1/2$ | $0$ |

For instance, at $r=5$ and $y=2$, the old rows $0,1,2,3,4$ move to $2,3,4,0,1$. Only the row leaving zero and the row entering zero suffer a net loss. There are always exactly two such rows, whatever the size of the move. With uniform $\ell$ their combined effect is

$$
\frac2n\left[-\frac14+\frac{r-2}{4r}\right]=-\frac1{rn}.
\tag{20}
$$

**Returning to the true parameters.** By (16), $a_i$ and $a$ are within $O(\sqrt{r/n})$ of $1/2$. The displayed variance and squared displacement are uniformly Lipschitz in these two parameters, and the old row law $\rho$ is within $O(1/n)$ of uniform. These changes cost $O(\sqrt{r/n}/n+1/n^2)$ in (20).

The score of the row label itself changes by

$$
\sum_\ell \rho_\ell\log\frac{\rho_\ell}{\rho_{\ell+y}}
\le \sum_\ell\frac{(\rho_\ell-\rho_{\ell+y})^2}{\rho_{\ell+y}}
=O(r/n^2),
$$

where indices are cyclic. We used $\log t\le t-1$, $\min_j\rho_j\ge1/(2r)$ and $\sum_\ell|\rho_\ell-\rho_{\ell+y}|\le4\epsilon=O(1/n)$. Including the error of (18), the absolute error relative to $1/(rn)$ is

$$
O\!\left(\sqrt{r^3/n}+r^3/n\right).
$$

Hence every single replacement decreases the expected score by at least $1/(2rn)$ if $n\ge Cr^8$ and $C$ is sufficiently large.

**Allowing simultaneous replacements.** With two or three fixed replacements, the variance change and the displacement from the new reference mean are bounded by absolute constants. The row law is again a cyclic shift. Equation (18) therefore bounds the possible score increase by $O(1/n)$. For four or more replacements use the crude bound $-\log Q(s)\le Cn$, valid since $\beta_j\in[1/4,3/4]$, $\rho_j\ge1/(2r)$ and $r\le n$.

We recover the original system by mixing these experiments. First choose which ordinary inputs are interior, then their interior values. The other ordinary inputs are independent coins with the comparison biases. Independence gives probability at least $\tau(1-\tau)$ of a single replacement. The probabilities of at least two and at least four are bounded by $\tau^2/2$ and $\tau^4/24$, respectively, by summing over subsets of the indicated size. Consequently the expected score increases by at most

$$
-\frac{\tau(1-\tau)}{2rn}+O\!\left(\frac{\tau^2}{n}+n\tau^4\right).
$$

For $\tau>0$ divide the error by $\tau/(rn)$. The result is $O(r\tau+rn^2\tau^3)=O((r^2+r^4)/n)$ by (16). Since $\tau\le1/4$, the whole expression is strictly negative for a sufficiently large absolute $C$ in the theorem. This comparison remains strict however small the positive value of $\tau$ may be. By Lemma 5.1 and the entropy upper bound $H(S)\le\mathbb E[-\log Q(S)]$, competitiveness forces $\tau=0$.

**Equality.** We are left with the endpoint comparison. In each row the entropy of the quotient is at most $h_{d_j}$. Equality overall requires the unique row weights $w^*$ from Section 1.1 and equality in every positive row. The equality case of the fair-coin maximum [3, 8] forces each ordinary coin to be fair in a nonzero row, and the remaining coin to be fair in the zero row. Conversely these input laws realize (2). This proves both the value and the equality assertion. ∎

## 6. When the alphabet grows arbitrarily fast

Consider an input that assigns probability $1/3$ to the symbol 1 and splits the rest between the endpoints. It uses the interior a third of the time, but its expected distance from an endpoint is only $1/(3r)$. This is why Section 3 needed a relation between $n$ and $r$. For Theorem 1.2 it will suffice to control distances. We can therefore ignore variations on the finest grid scale.

### 6.1. Which features of the residue do we need?

Recall $\chi_r(0)=0$ and $\chi_r(y)=y-1/2$ on the other grid points. Two uniform grid averages, obtained by summing the first two powers of $j$, are

$$
v_r=\mathbb E_u \chi_r^2=\frac{(r-1)(r-2)}{12r^2},\qquad
\bar g_r=\mathbb E_u g=\frac{1-r^{-2}}6=c_r-v_r .
$$

Consider the candidate with its residue weights replaced by $u$. In this model $A=\bar g_r$, $B=0$, and $\mathbb E[T\mid Y]-n/2=\chi_r(Y)$, so $V=v_r$. Its entire conditional mean profile is a straight line on the nonzero residues, with the midpoint value assigned at zero.

Our objective is to show that every competitive system has nearly these same values of $A,B,V$. The useful direction is a *lower* bound on $A+2\sqrt{Vv_r}$. Together with the upper bound on $A+B+V$ it will leave the square $(\sqrt V-\sqrt{v_r})^2$. To get that lower bound we compare the correlation of the sum with the centered residue function before and after reflection.

### 6.2. How reflection changes a few frequencies

For an integer frequency $k$ define

$$
\xi_k=\mathbb E[(T-\mathbb ET)e^{2\pi i kT}],\qquad
\widetilde\xi_k=\mathbb E[(\widetilde T-n/2)e^{2\pi i k\widetilde T}] .
$$

These are Fourier moments of the conditional means because the exponential depends only on the residue. Put $m=\lfloor n^{3/20}\rfloor$. The choice of exponent will be explained at the end of the variance estimate.

**Lemma 6.1 (reflection at low frequencies).** Suppose $H(S)\ge\log Z_{n,r}$. Let $\mathcal K$ consist of at most $2m$ integers, distinct and nonzero modulo $r$, with $|k|\le2m$. Then

$$
\left(\sum_{k\in\mathcal K}|\widetilde\xi_k|^2\right)^{1/2}
\le\sqrt V+O(n^{-1/40}).
\tag{21}
$$

*Proof.* Fix $k$. Write $f_i=\mathbb E e^{2\pi i k U_i}$ and $\alpha_i=\mathbb E[(U_i-\mu_i)e^{2\pi i k U_i}]$. By independence,

$$
\xi_k=\sum_i\alpha_i\prod_{j\ne i} f_j .
$$

Since $\mathbb E(U_i-\mu_i)=0$, we may subtract 1 from the exponential in $\alpha_i$. The estimate $|e^{2\pi ikx}-1|\le2\pi |k|\min(x,1-x)\le4\pi |k|g(x)$ therefore gives $\sum_i(|\alpha_i|+|\widetilde\alpha_i|)\le C|k|A=O(|k|)$. Reflection gives $\widetilde f_i=\Re f_i$ and

$$
\widetilde\alpha_i=\mathrm i\,\Im\bigl(\alpha_i+(\mu_i-1/2)f_i\bigr),\qquad
|\widetilde\alpha_i|\le|\alpha_i|+|f_i|/2 .
$$

Let $F=\prod_i|f_i|=|\mathbb E e^{2\pi i k Y}|$. Although $F$ is small, omitting one factor from the product may make it large. At most one summand needs special treatment. If some $|f_i|\le\sqrt F$, every term except the one omitting $i$ contains that small factor. Those remaining terms sum in absolute value to at most $C|k|\sqrt F$, both before and after reflection. The exceptional term after reflection is bounded by its old modulus plus $F/2$. Bound its old modulus by $|\xi_k|$ plus the sum of the other moduli. If every $|f_i|>\sqrt F$, all omitted-factor products are already at most $\sqrt F$. The first case also covers $F=0$. This proves

$$
|\widetilde\xi_k|\le |\xi_k|+C(1+|k|)\sqrt F .
\tag{22}
$$

For $k\in\mathcal K$, $F\le2\delta=O(n^{-1/2})$. To sum (22), view the exponentials as vectors in $L^2(w)$. Their Gram matrix has diagonal entries 1. Each off-diagonal entry is a nonconstant residue coefficient and has modulus at most $2\delta$. Thus the Gram matrix has operator norm at most $1+C m/\sqrt n$ by its absolute row sums. Applying this bound to the inner products with $\mathbb E[T-\mathbb ET\mid Y]$, whose squared norm is $V$, gives

$$
\sum_{k\in\mathcal K}|\xi_k|^2\le(1+C m/\sqrt n)V.
$$

Indeed, let $T_{\mathcal K}$ send a coefficient vector to the corresponding linear combination of exponentials. The Gram matrix is $T_{\mathcal K}^*T_{\mathcal K}$, with norm $\|T_{\mathcal K}\|^2$. The adjoint $T_{\mathcal K}^*$ takes the inner products in this display, up to complex conjugation. Finally, (22) costs $O(m^{3/2}n^{-1/4})$ in Euclidean norm, by summing $(1+|k|)^2$ over the frequencies. This is $O(n^{-1/40})$. ∎

### 6.3. A bound independent of the number of rows

**Lemma 6.2 (uniform variance estimate).** Every competitive system satisfies

$$
A+2\sqrt{Vv_r}\ge c_r+v_r-Cn^{-1/40}.
\tag{23}
$$

*Proof.* It suffices to treat large $n$. Put $X=\widetilde T-n/2$. The quadratic rounding bound (10), expanded with $R=X-\chi_r(\widetilde Y)$, says

$$
A+2\mathbb E[X\chi_r(\widetilde Y)]
\ge (1-\widetilde w_0)/4+\mathbb E \chi_r(\widetilde Y)^2.
$$

We can use this inequality directly when all the residue frequencies fit in Lemma 6.1. On a finer grid we first smooth the jump of the centered residue function.

**Case 1. All frequencies fit.** Suppose $r\le2m$. Take a representative $|k|\le r/2$ of each nonzero grid frequency, using only one representative at $r/2$ if $r$ is even. The coefficients in the finite Fourier expansion of $\chi_r$ have squared sum $v_r$ by Parseval, with zero constant term. Pair this expansion with (21) and apply Cauchy–Schwarz. The cross term is at most $2\sqrt{v_r}(\sqrt V+O(n^{-1/40}))$. On the right, $|\widetilde w_j-1/r|\le2\delta$ for every $j$, so the error in replacing the two averages by their uniform values is $O(r/\sqrt n)$. This proves (23).

**Case 2. Only low frequencies fit.** Suppose $r>2m$. The $2m$ frequencies $0<|k|\le m$ are distinct modulo $r$. We want to test against the periodic sawtooth $\chi(y)=\{y\}-1/2$. It has a jump at each integer, exactly where the choice of bin matters. Smoothing the test is equivalent to perturbing the sum. To keep the rounding inequality we must perform this perturbation on an input whose allowed range can accommodate it.

**Smoothing and its Fourier cost.** Put $\eta=m^{-1/2}$ and let $Z$ be the sum of four independent uniforms on $[-\eta/4,\eta/4]$, independent of the inputs. Thus $|Z|\le\eta$. Write $\chi_\eta(y)=\mathbb E \chi(y+Z)$. With Fourier coefficients taken against $e^{-2\pi i k y}$ on $[0,1]$, we have

$$
\widehat \chi_\eta(0)=0,\qquad
\widehat \chi_\eta(k)=-\frac1{2\pi i k}
\left(\frac{\sin(\pi k\eta/2)}{\pi k\eta/2}\right)^4\quad (k\ne0).
$$

![A nine-point grid with the special value at zero, and the same sawtooth averaged over a sum of four independent uniform shifts.](figures/residue-profile.png)

*Figure 2. The jump at residue zero.* The horizontal axis uses representatives between $-1/2$ and $1/2$. On the left the dots give $\chi_r$ for $r=9$. On the right the solid curve is $\chi_\eta$ for $\eta=1/5$. Outside the shaded interval the test is affine over the entire range of the perturbation, so averaging leaves it unchanged.

The first factor in the coefficient formula is obtained by integrating $y-1/2$ once by parts. Each uniform average supplies one sine factor. Averaging translations cannot increase the $L^2$ norm, so $\|\chi_\eta\|_2\le1/\sqrt{12}$. For the low frequencies apply (21). For every other nonzero $k$, the sum formula in Lemma 6.1 gives $|\widetilde\xi_k|\le C|k|$, even at multiples of $r$. The high-frequency contribution is thus at most $C\eta^{-4}\sum_{k>m}k^{-4}=O(m^{-1})$. We obtain

$$
2\mathbb E[X\chi_\eta(\widetilde T)]
\le 2\sqrt{V/12}+O(n^{-1/40}+m^{-1}).
\tag{24}
$$

**Where can the noise be placed?** Condition on the unordered pairs of possible values of the reflected inputs. Write the pairs as $\{x_i,1-x_i\}$ with $0\le x_i\le1/2$. Given these pairs, denoted collectively by $O$, independent fair signs choose between the two values. Put $A_O=\sum_i x_i(1-x_i)$, so that $\mathbb E[X^2\mid O]=n/4-A_O$ and $\mathbb E A_O=A$.

If some $x_i\ge\eta$, add $Z$ to that input. It stays symmetric and inside $[0,1]$, and the sum now avoids integers almost surely. The centered quotient is

$$
\lfloor\widetilde T+Z\rfloor-(n-1)/2=X+Z-\chi(\widetilde T+Z).
$$

By (9) its conditional second moment is at most $(n-1)/4$. Expand the square, use $\mathbb E[XZ\mid O]=0$, and bound $|2Z\chi|\le\eta$. This yields

$$
A_O+2\mathbb E[X\chi_\eta(\widetilde T)\mid O]
\ge 1/4+\mathbb E[\chi(\widetilde T+Z)^2\mid O]-\eta .
$$

**What if every input lies too close to the endpoints?** We need a lower bound on the left side that does not grow with $n$. Fix the other signs and $Z$, and call their total $y$. The contribution of the $i$th centered input to twice the cross expectation is

$$
(1/2-x_i)\,[\chi(y-x_i)-\chi(y+x_i)] .
$$

The function $\chi$ has slope 1 between downward jumps. Thus the bracket is at least $-2x_i$, even if the interval crosses a jump. Adding $x_i(1-x_i)$ leaves at least $x_i^2$. Consequently the left side is nonnegative for every configuration.

It remains to show that configurations with every $x_i<\eta$ are rare. Call this event $E$. The residue is that of a signed sum $\sum_i\pm x_i$. On $E$ its conditional second moment before reduction modulo one is $\sum x_i^2\le\eta\sum x_i$. Since $\mathbb E\sum x_i\le2A=O(1)$, for $0<t<1/4$ Chebyshev's inequality gives

$$
\Pr(E)\le\Pr(\operatorname{dist}(\widetilde T,\mathbb Z)\le t)+C\eta/t^2 .
$$

The first term is small because the reflected sum is nearly uniform at each nonconstant frequency. For a direct estimate, the function

$$
P_t(y)=\left(1-\frac{\operatorname{dist}(y,\mathbb Z)}{2t}\right)_+
$$

is at least $1/2$ within distance $t$ of an integer. It is the normalized overlap of an interval of length $2t$ on the circle with its translate by $y$. Its Fourier coefficients are therefore nonnegative squares times a common constant and sum to $P_t(0)=1$. Its uniform grid average is $O(t+1/r)$ by counting points in its support. Replacing the grid law by $\widetilde w$ costs at most $2\delta$ since their constant frequencies agree. Taking $t=\eta^{1/3}$ gives

$$
\Pr(E)=O(\eta^{1/3}+r^{-1}+n^{-1/2}).
$$

**Combining the estimates.** The periodic function $\chi^2$ is continuous, has mean $1/12$ and has Fourier coefficients $O(k^{-2})$ away from zero. Smoothing by $Z$ only reduces their moduli. The nonzero multiples of $r$ contribute $O(r^{-2})$, and all remaining frequencies together contribute $O(\delta)$. Hence

$$
\mathbb E \chi(\widetilde T+Z)^2=1/12+O(n^{-1/2}+r^{-2}).
$$

Average the conditional rounding bound, losing at most $\Pr(E)/2$ since $1/4+\chi^2\le1/2$. Use (24) to conclude $A+2\sqrt{V/12}\ge1/3-O(n^{-1/40})$. Here $1/r=O(1/m)$, and replacing $1/4$ and $1/12$ by $c_r$ and $v_r$ costs $O(1/r)$ in this range. This proves (23). ∎

The cutoff was chosen to balance two errors. Using $m$ Fourier modes on either side of zero costs $m^{3/2}n^{-1/4}$ in (21). Allowing a perturbation of width $m^{-1/2}$ makes the exceptional probability of order $m^{-1/6}$. Equating these powers gives $m\asymp n^{3/20}$ and a common error of order $n^{-1/40}$. This explains the exponent in (3).

### 6.4. From an entropy estimate to the shape of the inputs

*Proof of Theorem 1.2.* Subtract (23) from the upper bound on $A+B+V$ in (7), and complete the square. We obtain

$$
B+(\sqrt V-\sqrt{v_r})^2\le Cn^{-1/40},\qquad L\ge c_r-Cn^{-1/40}.
$$

In (8) the deficit $L$ has coefficient $2/n$. Thus the error $n^{-1/40}$ in the variance estimate becomes $n^{-41/40}$ in the entropy estimate. More precisely,

$$
0\le H(S)-\log Z_{n,r}\le C n^{-41/40}-D(w\Vert u)
$$

for every competitive system. Maximizing proves (3), including the stated expansion by Lemma 2.1.

**Total distance from the endpoints.** As $V$ is bounded, $|V-v_r|=O(n^{-1/80})$. Using (7) and (23) on the two sides gives $|A-\bar g_r|=O(n^{-1/80})$. Also $\mathbb E_w g=\bar g_r+O(n^{-1/2})$ by total variation. Hence $W=O(n^{-1/80})$. Since $\bar g_r\ge1/8$, Lemma 2.3 gives an index $*$ such that $\sum_{i\ne *}\mathbb E g(U_i)=O(n^{-1/80})$. The first estimate in (4) follows from $\min(x,1-x)\le2g(x)$.

**The distinguished input.** On the circle the distance between $U_*$ and $Y$ is bounded by the sum of the other inputs' distances from the nearest integer. The first estimate controls its expectation. The law of $Y$ is within $O(n^{-1/2})$ of uniform on the grid in total variation. Thus, for the circle distance, the distinguished law is within $O(n^{-1/80})$ of the uniform grid law in $W_1$.

Passing back to an interval requires care. The circle identifies 0 with 1, so a mass at one endpoint can be mistaken for a mass at the other. Split the uniform grid mass at zero equally between the two endpoints, obtaining an interval law of mean $1/2$. If $f$ is 1-Lipschitz on the interval, subtract $[f(1)-f(0)]x$. The resulting function agrees at the two endpoints and is 2-Lipschitz for the circle distance. It follows that the interval transport cost is at most twice the circle cost plus the absolute difference of the means.

The interval formula used here is elementary on a grid. Every coupling must transport at least the absolute difference of the two cumulative probabilities across each cut. Matching quantiles crosses each cut in only one direction and attains this sum times the mesh. A piecewise linear test of slopes $1$ or $-1$ chosen to match those differences attains the same value by summation by parts. This justifies testing with 1-Lipschitz functions.

The mean error is at most $\sqrt B=O(n^{-1/80})$. The uniform lift differs from (2) by $O(1/n)$ in total variation, since $A_n/A_{n-1}=1+O(1/n)$. This proves the second estimate in (4).

**The other inputs.** Given $U_i=x$, round it to 1 with probability $x$ and to 0 otherwise. This preserves the mean and costs $2\mathbb E g(U_i)$ in expected distance. The resulting coin is at distance $|\mu_i-1/2|$ from the fair coin. Hence

$$
\sum_{i\ne *}W_1(\mathcal L(U_i),e)^2
\le 8\left(\sum_{i\ne *}\mathbb E g(U_i)\right)^2+2B=O(n^{-1/40}).
$$

For the bounded values of $n$ set aside above, the entropy gap is at most $\log(nr+1)-\log r\le\log(n+1)$, and every transport distance is at most 1. Increasing the absolute constant covers all those values uniformly in $r$. ∎

### 6.5. How many inputs can use every symbol?

An estimate in $W_1$ cannot detect a zero probability. One may spread a tiny amount of mass over all the missing symbols and move arbitrarily little in $W_1$. Nevertheless, at an exact maximizer we can bound how many inputs give positive probability to every symbol, even on grids far finer than those covered by Theorem 1.1. Call such an input *fully supported*.

The argument uses one estimate about ordinary inputs. It is useful to state it separately because it concerns the entropy gained by adding just **one** uniform grid variable.

**Lemma 6.3 (one uniform grid input).** Let $N\ge2$ and let $X_1,\ldots,X_N$ be independent on $\{0,\ldots,r\}$. Write $U_i=X_i/r$ and set

$$
\mathcal D=\sum_i\mathbb E\min(U_i,1-U_i)+\sum_i(\mathbb E U_i-1/2)^2.
$$

If $\mathcal D\le1/32$ and $V$ is independent and uniform on $\{0,\ldots,r-1\}$, then

$$
H\left(V+\sum_{i=1}^N X_i\right)\ge\log r+h_N-\frac{100\mathcal D}{N}.
$$

For fair endpoint coins each count contributes a disjoint interval of $r$ outputs. With small inward displacements these intervals overlap. Appendix B shows that the information lost is $o(1/N)$ whenever $\mathcal D=o(1)$. The extra factor $1/N$ will matter below.

<a name="proposition-6-4"></a>

**Proposition 6.4 (full support).** There is an absolute $n_0$ such that for all $n\ge n_0$ and every $r\ge2$, at most two inputs at any Shannon maximizer are fully supported.

Every input at a maximizer must use both endpoints. Indeed, if either endpoint is absent, translate the support into $\{0,\ldots,r-1\}$ and add an independent fair choice of 0 or 1 to this input. This mixes two distinct translates of the output and strictly increases entropy. Thus the proposition forces at least $n-2$ inputs to omit an interior symbol. It still permits them to use other interior symbols.

*Proof.* Suppose along a sequence $n\to\infty$ we can select three fully supported inputs at a maximizer. Theorem 1.1 forces $r\to\infty$. We use only these three, regardless of how many other inputs are fully supported.

**Step 1. What strict positivity allows us to vary.** Write the product of the three probability polynomials as $R(z)L(z)$, with the real roots in $R$ and the nonreal roots in $L$, both normalized at 1. The real roots are negative, so $R$ is the probability polynomial of a sum of independent coins. The coefficients of $L$ need not be positive. Write $D=\deg L$.

Let $S_0$ be the sum of the other inputs. For any law on $\{0,\ldots,D\}$ with probability polynomial $Q$, take independent $Z_R,Z_Q$ of laws $R,Q$, independent of $S_0$. We claim that

$$
H(S)\ge H(S_0+Z_R+Z_Q).
$$

The right side need not itself be attainable by the original number of inputs. To prove the claim replace $L$ by $(1-t)L+tQ$ for small positive $t$. Its nonreal roots stay in small disjoint neighborhoods of the old nonreal roots, preserving multiplicity counts in each neighborhood. Assign the perturbed conjugate pairs back to the three original factors in their original numbers, keep each factor's real roots, and normalize each factor at 1. Even for a shared multiple root these new real polynomials converge coefficientwise to the original ones. All their coefficients remain positive for sufficiently small $t$. The new output is the mixture of the two laws in the display with weights $1-t,t$. If the second entropy were larger, concavity would contradict maximality.

**Step 2. Almost all the roots can be varied.** We show that $D=3r-o(r)$. Each of the three normalized input laws is close either to the fair endpoint law or to the distinguished law by (4). As $r,n\to\infty$ the latter tends to the uniform law on $[0,1]$. Hence for each fixed $\epsilon>0$ there is a positive lower bound on the mass in both $[0,\epsilon]$ and $[1-\epsilon,1]$. No lower bound on the mass at either endpoint itself is needed.

For any one of the three polynomials $P$, this implies $\log P(1/2)=o(r)$, since $P(1/2)\ge c_\epsilon 2^{-\epsilon r}$. The reversed polynomial $z^rP(1/z)$ satisfies the same estimate. We need only a bound on negative roots. Related results on the distribution of all the roots are discussed by Hughes and Nikeghbali [11]. Here is a direct argument that the number of negative roots is $o(r)$.

Fix $0<b<1$. For each root $-u$ with $0<u\le b$, divide out $(z+u)/(1+uz)$. The quotient is analytic in the unit disk and still has modulus at most one on its boundary. At $1/2$ each removed factor has modulus at most $(1/2+b)/(1+b/2)<1$. The maximum modulus principle and the estimate at $1/2$ imply that only $o(r)$ such factors can occur. Reversal gives the same conclusion for $u\ge1/b$.

It remains to exclude a positive fraction of the roots concentrating at $-1$. For any fixed $\eta\in(0,1/4)$, let $k$ count the roots within $\eta$ of $-1$. On $|z+1|=1$ we have $|P(z)|\le2^r$. Divide out the $k$ linear factors there and apply the maximum modulus principle to the quotient. Putting the factors back on the smaller disk gives

$$
\max_{|z+1|\le\eta}|P(z)|\le2^r\left(\frac{2\eta}{1-\eta}\right)^k.
$$

If a fraction $c>0$ of the roots were negative and real along a subsequence, then $k\ge cr/2$ eventually for any fixed $\eta$, by the preceding paragraph. Choose $\eta$ so small that the last bound is at most $e^{-r}$. This makes $\log|P|$ at most $-r$ on a fixed arc of the unit circle, and it is nonpositive elsewhere. The Poisson upper bound for $\log|P(1/2)|$ then gives a negative multiple of $r$, a contradiction. Indeed the Poisson kernel at $1/2$ is at least $1/3$ on the circle, and boundary zeros cause only integrable logarithmic singularities. This proves the assertion about $D$.

**Step 3. Use the available degree to separate two copies.** In Step 1 take $Z_Q=V+\ell B$ where $V$ is as in Lemma 6.3, $B$ is an independent fair coin and $\ell=D-r+1=(2+o(1))r$. Its support fits because $\ell+r-1=D$.

Outside the selected three there are at least $N=n-4$ ordinary inputs, meaning inputs other than $*$ in (4). Let $Z$ be the sum of any $N$ of them plus $V$. Dropping the remaining independent terms can only lower entropy, so $H(S)\ge H(Z+\ell B)$. By (4) the quantity $\mathcal D$ of Lemma 6.3 is $o(1)$, since $|\mathbb E U_i-1/2|$ is at most the corresponding $W_1$ distance to the fair coin.

How much entropy does the shift add? Put $Y'=Z+\ell B$. Conditioning on $B$ gives $H(Y')-H(Z)=I(B;Y')$. Pinsker's inequality for the conditional law of $B$, followed by Cauchy–Schwarz, gives

$$
\begin{aligned}
I(B;Y')&\ge2\operatorname{Var}(\mathbb E[B\mid Y'])
\ge\frac{2\operatorname{Cov}(B,Y')^2}{\operatorname{Var}Y'}\\
&=\frac{\ell^2}{8\operatorname{Var}Z+2\ell^2}.
\end{aligned}
$$

Here $\operatorname{Cov}(B,Y')=\ell/4$ and $\operatorname{Var}Z\le r^2(N/4+1/12)$. Thus the shift gains at least $(2+o(1))/n$. Since $h_{n-4}=G_n-2/n+O(n^{-2})$, this recovers the whole first-order cost of omitting four inputs. We obtain

$$
H(S)\ge \log r+G_n-o(1/n).
$$

But Theorem 1.2 and $r\to\infty$ give $H(S)=\log r+G_n-1/(2n)+o(1/n)$. The contradiction proves Proposition 6.4. ∎

For all $n$ this gives an absolute bound on the number of fully supported inputs, since for $n<n_0$ we can simply use $n$. The argument does not exclude a second fully supported input. With only two factors the available shift is about $r$ instead of $2r$, and its information gain is too small for the same contradiction.

## 7. Collision probability

A collision asks whether two independent realizations of the sum agree. The answer is a quadratic expression in the output probabilities. This makes it possible to remove every symmetry assumption by an exact identity, even for a small number of summands.

### 7.1. Why reflection works for collisions

*Proof of Theorem 1.3.* For a real sequence $p$ of finite support write $\|p\|_2^2=\sum_s p_s^2$. Fix a single input law $a$ and let $R$ be the convolution of the other inputs. Write $a^\leftarrow(x)=a(r-x)$. We first claim that

$$
\|a*R\|_2^2=\|a^\leftarrow*R\|_2^2 .
$$

Indeed, in the expansion of the left side the coefficient multiplying $a(x)a(y)$ is $\sum_s R(s-x)R(s-y)$. This depends only on the difference $x-y$ and is unchanged if the sign of that difference is reversed. Now apply the parallelogram identity to the two outputs. It gives the exact gain from symmetrizing one input,

$$
\|a*R\|_2^2-\left\|\frac{a+a^\leftarrow}{2}*R\right\|_2^2
=\tfrac14\|(a-a^\leftarrow)*R\|_2^2.
$$

This vanishes only if $a=a^\leftarrow$, since convolution corresponds to multiplication of polynomials and $R$ is nonzero. Repeating for each coordinate shows that any minimizing system is symmetric in every input.

### 7.2. Choosing the row weights and proving optimality

Write $\ell_d=\sum_k b_d(k)^2$. If a row has conditional law $b_d$ and mass $w$, it contributes $w^2\ell_d$ to the collision probability. Under the candidate construction, minimizing $\sum_j w_j^2\ell_{d_j}$ subject to $\sum_j w_j=1$ gives

$$
c=\left(\sum_j\ell_{d_j}^{-1}\right)^{-1},\qquad
w_j=\frac{c}{\ell_{d_j}},\qquad q(kr+j)=c\,\frac{b_{d_j}(k)}{\ell_{d_j}} .
$$

Indeed, Cauchy–Schwarz gives $1\le(\sum_j w_j^2\ell_{d_j})(\sum_j\ell_{d_j}^{-1})$, with equality at these weights. We have constructed an output $q$ with $\|q\|_2^2=c$. To see that no symmetric input system does better, expand the squared distance to $q$,

$$
\|p\|_2^2-c=\|p-q\|_2^2+2(\langle p,q\rangle-c).
$$

It remains to show $\langle p,q\rangle\ge c$. This is a linear test, just as in Proposition 2.4. Use $\psi_d(k)=b_d(k)/\ell_d$. It increases towards the center and has expectation 1 under $b_d$. At a boundary,

$$
\psi_n(k)\ge\tfrac12[\psi_{n-1}(k-1)+\psi_{n-1}(k)].
$$

The numerators satisfy Pascal's averaging identity, and $\ell_n\le\ell_{n-1}$ by convexity of the square. Condition on the distances from the center. In the all-endpoint case the test averages to 1. Otherwise apply the perturbation and (9) exactly as in Section 2.4. We obtain $\mathbb E_p\psi_{d_J}(K)\ge1$. Thus $\langle p,q\rangle\ge c$, as desired. The squared distance forces $p=q$ at equality.

### 7.3. Recovering the inputs from a single complex zero

Knowing the output law of a sum usually leaves several possible factorizations. Here a point on the unit circle determines how many factors have to be fair endpoint coins. Put $\zeta=\exp(i\pi/r)$. For every $0<k<r$ the point $\zeta^k$ lies strictly above the real axis. Hence a probability polynomial $P(z)=\sum_{k=0}^r p_k z^k$ can vanish at $\zeta$ only if every interior coefficient is zero. The two remaining coefficients must then be equal since $\zeta^r=-1$. Conversely, $(1+z^r)/2$ has a simple zero at $\zeta$.

The polynomial of $q$ contains $n-1$ such factors. The distinguished factor has positive interior coefficients, so the zero has multiplicity exactly $n-1$. Every factorization into $n$ input laws therefore contains precisely $n-1$ fair endpoint factors. Polynomial division determines the remaining one. This argument also recovers the inputs of the Shannon candidate from its output.

Finally, Vandermonde's identity gives

$$
\ell_d=4^{-d}\binom{2d}{d},\qquad
\frac{\ell_n}{\ell_{n-1}}=\frac{2n-1}{2n}.
$$

Substituting into $c$ yields (5). The distinguished input assigns $w_0/2$ to each endpoint and $w_j$ to each interior $j$, giving the probabilities in Theorem 1.3. ∎

### 7.4. Two uses can beat independent repetition

Suppose each user now sends a pair of symbols. Different users are still independent, but a user may correlate its first and second symbols. The receiver observes a pair of sums. To compute the collision probability we take two independent copies of this entire experiment and ask whether the two output pairs agree. With independent repetition of the best one-use law the answer is $c^2$.

Ajjanagadde and Polyanskiy [10, Proposition 3] exhibited an improvement for two binary users at Rényi orders above one. Here the fair endpoint factors from Theorem 1.3 give a construction for every alphabet in our setting, with a gain that remains positive as $r$ increases for fixed $n$.

<a name="proposition-7-1"></a>

**Proposition 7.1 (two uses).** For $n\ge3$ there are independent input pairs across users with collision probability at most $(1-\gamma_n)c^2$, where

$$
\gamma_3=1/225,\qquad \gamma_n=(2n-1)^{-2}\quad(n\ge4).
$$

Each of the two observed sums separately still has the optimal one-use law $q$.

*Proof.* Choose two of the fair endpoint users. Give one a preference for repeating its first symbol and the other an equally strong preference for switching. In the order $0,r$ for rows and columns, their joint probability matrices are

$$
\frac14\begin{pmatrix}1+\varepsilon&1-\varepsilon\\1-\varepsilon&1+\varepsilon\end{pmatrix},
\qquad
\frac14\begin{pmatrix}1-\varepsilon&1+\varepsilon\\1+\varepsilon&1-\varepsilon\end{pmatrix},
\qquad 0\le\varepsilon\le1 .
$$

The other users repeat independently. Put $u_0=(\delta_0+\delta_r)/2$ and $v_0=(\delta_0-\delta_r)/2$ and let $R$ be the remaining one-use convolution. Write $q=u_0*u_0*R$ and $D=v_0*v_0*R$. The two matrices above are $u_0\otimes u_0\pm\varepsilon v_0\otimes v_0$. Their terms linear in $\varepsilon$ cancel under convolution. The resulting output is $q\otimes q-\varepsilon^2 D\otimes D$, of squared norm

$$
c^2-2\varepsilon^2\langle q,D\rangle^2+\varepsilon^4\|D\|_2^4 .
$$

Thus a nonzero inner product already suffices for a strict gain at small $\varepsilon$. We compute both quantities to see how large a gain can be guaranteed.

Within row $j$, $q$ and $D$ have the forms $w_j b_d$ and $w_j e_d$, with $d=d_j\ge2$ and

$$
e_d=\tfrac14(\delta_0-2\delta_1+\delta_2)*b_{d-2}.
$$

Since $b_d=\tfrac14(\delta_0+2\delta_1+\delta_2)*b_{d-2}$, we have $e_d=b_d-\delta_1*b_{d-2}$. Alternatively their Fourier transforms have common phase and amplitudes $\cos^d(t/2)$ and $-\sin^2(t/2)\cos^{d-2}(t/2)$. Parseval and $\sin^2=1-\cos^2$ give

$$
\begin{aligned}
-\langle b_d,e_d\rangle&=\ell_{d-1}-\ell_d=\frac{\ell_d}{2d-1},\\
\|e_d\|_2^2&=\ell_{d-2}-2\ell_{d-1}+\ell_d
=\frac{3\ell_d}{(2d-1)(2d-3)} .
\end{aligned}
$$

Use $w_j^2\ell_{d_j}=cw_j$ and put

$$
a=\sum_j\frac{w_j}{2d_j-1},\qquad
b=\sum_j\frac{3w_j}{(2d_j-1)(2d_j-3)}.
$$

The collision probability divided by $c^2$ is $1-2\varepsilon^2a^2+\varepsilon^4 b^2$. For $n\ge4$ every $d_j\ge3$, so $b\le a$. Take $\varepsilon=1$ and use $a\ge1/(2n-1)$. For $n=3$ one has $b\le3a$ and $a\ge1/5$. Taking $\varepsilon=1/3$ gives the other bound. ∎

For $n=r=3$ take $\varepsilon=1/2$. On the common denominator $1048576$, the collision numerator falls from 14400 to 14263. Either sum viewed on its own has exactly the same law as before. Supplement R.2 optimizes $\varepsilon$ within this family.

## 8. What remains when the number of summands is fixed?

Theorem 1.1 allows any fixed alphabet and takes $n$ large. Two questions in the opposite direction help locate the limits of the argument. How large could an improvement be with just three inputs? What happens if the grid becomes arbitrarily fine with $n$ fixed?

### 8.1. Three summands and a bound in bits

<a name="proposition-8-1"></a>

**Proposition 8.1 (three summands).** For every $r\ge2$,

$$
0\le M_{3,r}-\log Z_{3,r}<0.0375\log 2 .
$$

In particular, for three users on $\{0,\ldots,6\}$ the maximum lies between $4.14173$ and $4.16503$ bits. The exact value for this alphabet remains open here. By comparison, the separate finite certificates in Supplement F.1 establish exactness for three users on four, five and six symbols, including the example in Figure 1.

*Proof.* When $n=3$ the natural test measures how far the normalized sum $T$ lies outside the central interval $[1,2]$. Set $\psi(t)=(1-t)_++(t-2)_+$. The piecewise linear interpolation of $(t-3/2)^2$ at the four integers $0,1,2,3$ is constant on the middle interval and has slopes $-2$ and $2$ on the outer intervals. Its interpolation error is exactly $g(\{t\})$. Thus

$$
(t-3/2)^2+g(\{t\})=1/4+2\psi(t).
$$

Put $p=(\mu_1+\mu_2+\mu_3)/3$. Taking expectations and using the definition of $W$ in Lemma 2.3 gives

$$
\mathbb E\psi(T)=\frac14+3(p-1/2)^2-\frac12\sum_i(\mu_i-p)^2-\frac W2.
$$

The last term records the loss from splitting the interior choices between users. For $0<\lambda\le3/2$, compare the law of $T$ with the distribution $Q_\lambda$ on $0,1/r,\ldots,3$ proportional to $\exp[-\lambda\psi(t)]$. Its normalizing constant is

$$
N_r(\lambda)=r+1+2\sum_{j=1}^r e^{-\lambda j/r}
=r+1+\frac{2(1-e^{-\lambda})}{e^{\lambda/r}-1}.
$$

We need to account for the possible displacement of the mean from $3/2$. Under $Q_\lambda$, $Z=T-3/2$ is symmetric with second moment at most that of the uniform grid law, namely $3/4+1/(2r)\le1$. This follows by oppositely ordering $Z^2$ and its probability weights. Since $|Z|\le3/2$, for $k\ge2$ each even moment is at most $9/4$ times the preceding even moment. As $9/4\le2k-1$, induction gives $\mathbb E_{Q_\lambda}Z^{2k}\le(2k-1)!!$. Expanding the exponential yields $\mathbb E_{Q_\lambda}e^{vZ}\le e^{v^2/2}$.

Compare now with the law obtained by tilting $Q_\lambda$ by $e^{vZ}$. Nonnegativity of relative entropy against the tilted law gives $D(\mathcal L(T)\Vert Q_\lambda)\ge3v(p-1/2)-v^2/2$. Choose $v=3(p-1/2)$ and subtract this bound from the cross-entropy. We get

$$
\begin{aligned}
H(S)\le{}&\log N_r(\lambda)+\lambda/4
 -(9/2-3\lambda)(p-1/2)^2\\
&-\frac{\lambda}{2}\left(\sum_i(\mu_i-p)^2+W\right).
\end{aligned}
\tag{25}
$$

For $r=6$ take $\lambda=1$. The lower endpoint in the proposition comes from (2), and the upper endpoint is the bound $(\log N_6(1)+1/4)/\log2$ rounded up.

For all $r$ at once take $\lambda=\log(9/4)$, $c=1+2(1-e^{-\lambda})/\lambda$ and $\lambda_*=A_3/A_2$. For $x>0$,

$$
\frac1{e^x-1}\le\frac1x-\frac12+\frac{x}{12}.
$$

Indeed, after multiplication by $12x(e^x-1)$ the difference has power-series coefficients $(k-3)(k-4)/k!$ at orders $k\ge5$, and all lower coefficients vanish. Consequently

$$
N_r(\lambda)\le cr+e^{-\lambda}+\frac{\lambda(1-e^{-\lambda})}{6r}
\le c(r+\lambda_*-1).
$$

The terms after $cr$ sum to less than $0.483$, while $c(\lambda_*-1)>0.570$. Using $Z_{3,r}=A_2(r+\lambda_*-1)$ in (25) bounds the gap in bits by $(\lambda/4+\log(c/A_2))/\log 2=0.0374709\ldots$. ∎

**The best bound available from all convex tests.** We can now compute exactly how much is lost by the relaxation in Section 2.5. Among all laws on this grid with $\mathbb E f(T)\le\mathbb E f(B_3)$ for every convex $f$, the unique entropy maximizer is $Q_{\lambda_0}$, where

$$
\mathbb E_{Q_{\lambda_0}}\psi=1/4,\qquad \lambda_0>0.
$$

This expectation starts at $(r+1)/(3r+1)$ when $\lambda=0$, decreases with derivative $-\operatorname{Var}_{Q_\lambda}\psi$, and tends to zero. This proves existence and uniqueness of $\lambda_0$. The test $\psi$ gives $\mathbb E\psi(T)\le\mathbb E\psi(B_3)=1/4$. Comparing with $Q_{\lambda_0}$ therefore bounds entropy by $\log N_r(\lambda_0)+\lambda_0/4$, with equality possible only at that law.

To check all the tests at once, round a variable of law $Q_{\lambda_0}$ to the neighboring integers. Its probability of rounding to 0 is $\mathbb E(1-T)_+$, and its probability of rounding to 3 is $\mathbb E(T-2)_+$. Their sum is $1/4$. By symmetry the rounded law is thus $(1,3,3,1)/8$, exactly $b_3$. Conditional Jensen proves every convex comparison, so the bound is attained.

The candidate $q^*$ has the same expected $\psi$, since $\psi$ is affine between successive integers. Thus the excess over the candidate is exactly $D(q^*\Vert Q_{\lambda_0})$. It is strictly positive by Proposition 2.5. The same proposition explains why no independent inputs can realize this higher-entropy output. The relaxation retains the rounded law but loses the requirement that the unrounded variable be a sum of independent inputs.

### 8.2. A finite test for the continuous question

Let $C_n$ denote the supremum of the differential entropy of a sum of independent $[0,1]$ inputs, requiring only that their sum have a density. Write $h_{\rm diff}$ for differential entropy. A uniform input and $n-1$ fair endpoint coins give $h_{n-1}$. This is the sharp value in the symmetric continuous problem [5, 6].

To relate the unrestricted problem to finite sums, shorten just the last input alphabet by one symbol. Let $N_{n,r}$ be the maximum Shannon entropy with the first $n-1$ inputs in $\{0,\ldots,r\}$ and the last in $\{0,\ldots,r-1\}$. The missing symbol leaves room for a uniform interval of length $1/r$ after scaling.

<a name="proposition-8-2"></a>

**Proposition 8.2 (continuous and discrete optima).** For every fixed $n\ge2$,

$$
C_n=\sup_{r\ge2}(N_{n,r}-\log r)
=\lim_{r\to\infty}(N_{n,r}-\log r)
=\lim_{r\to\infty}(M_{n,r}-\log r).
\tag{26}
$$

In particular $C_n=h_{n-1}$ if and only if $N_{n,r}=\log r+h_{n-1}$ for every $r\ge2$. Without symmetry, $0\le C_n-h_{n-1}\le Cn^{-41/40}$.

*Proof.* First restrict only the first $n-1$ continuous inputs to the grid $0,1/r,\ldots,1$, and let the last input $F$ be arbitrary. If the sum $S_c$ has a density then so does $F$, since the other inputs give a finite positive mixture of its translates. Put $J_F=\{rF\}$. This is also the fractional part of $rS_c$. Given $J_F$, the integer part of $rF$ takes values $0,\ldots,r-1$ almost surely, independently of the other inputs. Splitting the density of $rS_c$ into unit cells gives

$$
h_{\rm diff}(S_c)=h_{\rm diff}(J_F)-\log r+
H(\lfloor rS_c\rfloor\mid J_F)\le N_{n,r}-\log r .
$$

Here a density on a unit interval has entropy at most zero. Conversely, take an optimal finite system for $N_{n,r}$ and add an independent uniform variable on $[0,1]$ to its last input before dividing every input by $r$. Each integer output becomes a disjoint cell up to endpoints. Its conditional density is uniform there, giving exactly $N_{n,r}-\log r$. This proves the grid identity for each $r$.

For the limit, start with any independent continuous-model inputs $U_i$ whose sum has finite differential entropy. Replace them by $(1-\varepsilon)U_i+\varepsilon V_i$, where the $V_i$ are independent of everything else and have smooth densities supported in a compact subinterval of $(0,1)$. The new entropy is at least the old one plus $\log(1-\varepsilon)$, by scaling and concavity under mixtures of translations. Round the first $n-1$ new inputs to the grid and leave the last one smooth. The sum of the first $n-1$ changes by at most $(n-1)/r$. Uniform continuity of the last density therefore gives uniform convergence of the output densities. They are uniformly bounded and supported on $[0,n]$, so their entropies converge by continuity of $x\log x$ at zero. Let $\varepsilon$ decrease to zero and take the supremum. This proves the lower limit, and the grid identity provides the matching upper bound for every $r$.

Finally $M_{n,r}\ge N_{n,r}$. Adding a uniform unit cell to one input of a full discrete system and dividing by $r+1$ gives $M_{n,r}-\log(r+1)\le C_n$. This proves (26). The short model attains at least $\log r+h_{n-1}$ by uniform choice of the short input and fair endpoint choices for the others. The supremum identity proves the equivalence. Taking $r\to\infty$ in (3) gives the stated error bound. ∎

There is a direct consequence for counterexamples. Suppose even one short alphabet admits a gain of $\varepsilon>0$ over $\log r+h_{n-1}$. Multiply the first $n-1$ inputs by an integer $q\ge1$ and replace the last by $qX_n+V$, where $V$ is independent uniform on $\{0,\ldots,q-1\}$. The new sum reveals both the old sum and $V$, adding exactly $\log q$ in entropy. It beats the full-alphabet candidate of span $qr$ whenever

$$
qr A_{n-1}(e^\varepsilon-1)>A_n-A_{n-1}.
$$

This puts a precise limit on what eventual exactness settles. A single finite short-alphabet counterexample at a fixed number of summands would yield a continuous counterexample and infinitely many full discrete ones at that same number of summands.

### 8.3. What if the fractional part is uniform?

Here is an exact result that does not require symmetry of the inputs. Instead, suppose the fractional part of the sum is uniform. This can happen without a single uniform input on $[0,1]$. For example, add a fair choice of $0$ or $1/2$ to an independent uniform variable on $[0,1/2]$. The two half-intervals fit together exactly. Adding any number of endpoint coins leaves the fractional part unchanged.

<a name="proposition-8-3"></a>

**Proposition 8.3 (uniform fractional part).** Let $T$ be a sum of $n\ge2$ independent inputs in $[0,1]$. Suppose $Y=\{T\}$ is uniform on $[0,1)$. Then $T$ has a density and

$$
\mathbb E\operatorname{Var}(T\mid Y)\le (n-1)/4 .
$$

For $n=3,4$ we also have $h_{\rm diff}(T)\le h_{n-1}$. In each bound equality holds precisely for one uniform input on $[0,1]$ and $n-1$ fair endpoint coins, in any order.

*Proof.* Put $d=n-1$, $K=\lfloor T\rfloor$ and let $P_y$ be the conditional law of $K$ given $Y=y$. On the interval $k\le t<k+1$ the density of $T$ is $P_{t-k}(k)$, since $Y$ has density one. Hence

$$
h_{\rm diff}(T)=\int_0^1 H(P_y)\,dy .
$$

**Comparing variances.** Reflect each input independently as in Section 3. Write $\phi(t)=\mathbb E e^{itT}$. The nonconstant integer Fourier coefficients $\phi(2\pi k)$ vanish by uniformity. Since $|\widetilde\phi(t)|\le|\phi(t)|$ for every real $t$, they also vanish after reflection, so $\widetilde Y$ remains uniform. For real $z$, Parseval's identity in the variable $y$ gives

$$
\int_0^1 \big|\mathbb E[e^{izT}\mid Y=y]\big|^2\,dy
=\sum_{k\in\mathbb Z}|\phi(2\pi k+z)|^2 .
$$

This is the continuous version of selecting two copies in the same row. The right side cannot increase under reflection. Both sides equal one at $z=0$. Using two independent draws from the conditional law, the left side expands as $1-z^2\mathbb E\operatorname{Var}(T\mid Y)+O_n(z^4)$. The remainder is uniform in $y$ since $0\le T\le n$. Thus

$$
\mathbb E\operatorname{Var}(T\mid Y)
\le\mathbb E\operatorname{Var}(\widetilde T\mid\widetilde Y)
\le\mathbb E(\widetilde K-d/2)^2\le d/4 .
$$

The last inequality is (9) with the negative squared distance from the center. Uniformity rules out integer hits.

If equality holds, $\mathbb E[\widetilde K-d/2\mid\widetilde Y]=0$ and $\mathbb E(\widetilde K-d/2)^2=d/4$. In $\widetilde T-n/2=(\widetilde K-d/2)+(\widetilde Y-1/2)$ the cross term therefore vanishes. The variance is $d/4+1/12$. Symmetry gives $\operatorname{Var}\widetilde T=n/4-A$. Thus $A=1/6=\mathbb E g(Y)$ and $W=0$ for the original inputs. Lemma 2.3 forces all but one input to take endpoints. Uniformity of $Y$ determines the remaining input, and equality of the conditional variance forces all endpoint coins to be fair.

**From variance to entropy.** For $d=2$ or $3$ the fair binomial has only two distinct positive masses. Its negative log probability on the support is exactly quadratic,

$$
-\log b_d(k)=a_d+\beta_d(k-d/2)^2,\qquad
\beta_2=\log 2,\quad \beta_3=\tfrac12\log 3 .
$$

Let $P$ be any law on $\{0,\ldots,d\}$ of mean $\mu$. The moment generating function of $B_d-d/2$ is $\cosh(v/2)^d\le e^{dv^2/8}$. Tilting as in the proof of Proposition 8.1, then maximizing $v(\mu-d/2)-dv^2/8$, gives $D(P\Vert b_d)\ge2(\mu-d/2)^2/d$. Subtract this from the expected negative log probability to get

$$
H(P)-h_d
\le\beta_d(\operatorname{Var}P-d/4)
 -(2/d-\beta_d)(\mu-d/2)^2 .
$$

Both coefficients $\beta_d$ and $2/d-\beta_d$ are positive. Integrating over the conditional laws $P_y$ proves the entropy bound and forces equality in the variance bound at any maximizer. The stated inputs attain both bounds. ∎

This last step explains the restriction to three or four inputs. With five inputs the row law $b_4=(1,4,6,4,1)/16$ needs a further term $(\log(32/27))\mathbf{1}_{\{k\in\{0,4\}\}}$ in addition to a quadratic. To see the effect, add $\varepsilon(1,-4,6,-4,1)$ to $b_4$ for small positive $\varepsilon$. This preserves total mass, mean and variance, yet the entropy derivative at zero is $2\log(32/27)>0$. Choosing this count independently of a uniform fractional part would pass the variance test and beat $h_4$. The equality case in Proposition 8.3 rules out such an independent-sum representation.

The discrete analogue for three and four inputs already has to confront this extra term in row zero, where there is one more coin. Supplement F.5 handles that row.

### 8.4. The remaining Shannon question

The first unrestricted three-input case beyond our certificates has seven symbols. The identity in Section 1.2 suggests comparing the gain within rows with the loss from changing the row probabilities. There are two distinct obstacles. An individual row can beat its binomial benchmark, as in Example 1. Conversely, a distribution on the entire output grid can pass all the convex comparisons and still be unattainable, as in Proposition 2.5. Any argument based on these comparisons needs additional information about how the output factors into independent inputs.

The supplements give two ways to recover such information. Proposition B.1 works when all but one input rarely use the interior, with a threshold independent of the alphabet at fixed $n$. Proposition B.3 works when a single input law lies sufficiently close to a specified family, with no restrictions on its partners. Neither condition is known here to hold for every maximizer. The unrestricted Shannon conjecture remains open in this work.

## Appendix A. The binomial score calculation

This appendix proves Lemma 5.2 and the fair-binomial estimate used in Lemma 2.1. We give the local expansion, average the terms that could affect the sign of (20), and finally adjust the center for biased coins.

**The local calculation.** For $x=k-d/2$ and $|x|\le d/4$, recall (19). Here is the origin of the three corrections on the second line. Write $t=x/d$. The factorials in the binomial coefficient have arguments $d$, $d(1/2+t)$ and $d(1/2-t)$. All are at least $d/4$. In the expansion

$$
\log j!=(j+1/2)\log j-j+\tfrac12\log(2\pi)+1/(12j)+O(j^{-3}),
$$

the principal terms give

$$
d\bigl[(1/2+t)\log(1+2t)+(1/2-t)\log(1-2t)\bigr]
=2dt^2+\tfrac43dt^4+O(dt^6).
$$

After the constant $\tfrac12\log(\pi d/2)$ is extracted, the logarithmic prefactor contributes $\tfrac12\log(1-4t^2)=-2t^2+O(t^4)$. The $1/(12j)$ terms contribute

$$
\frac{1}{12d}\left(\frac{1}{1/2+t}+\frac{1}{1/2-t}-1\right)
=\frac1{4d}+O(t^2/d).
$$

All Taylor remainders here are uniform for $|t|\le1/4$. These three lines give (19).

**Averaging the score.** In Lemma 5.2 the quotient $D$ is a sum of independent coins plus an integer carry between 0 and 3. Its number of coins differs from $d$ by at most four. It lies in $\{0,\ldots,d\}$ because its output residue is $j$. Set $X=D-d/2$. Equation (16) and Cauchy–Schwarz give

$$
|\mathbb E X|\le C(1+\sqrt r),\qquad
\sigma^2:=\operatorname{Var}D=d/4+O(1),\qquad
|\beta-1/2|\le C\sqrt r/n .
$$

Indeed the total bias of the ordinary coins satisfies

$$
\left|\sum_{i\ne *}(a_i-1/2)\right|
\le\sqrt{(n-1)\sum_{i\ne *}(a_i-1/2)^2}=O(\sqrt r).
$$

Omitting at most three coins and adding a carry changes this estimate by a bounded amount. Each coin's variance deficit is the square of its deviation from fairness.

For a sum of at most $n$ independent coins, expansion about its own mean gives third centered moment $O(n)$ and fourth centered moment $3\sigma^4+O(n)$. For the fourth moment the terms involving two distinct indices twice supply the Gaussian term, and the single-index corrections are bounded in sum by $O(n)$. Similarly the sixth centered moment is $O(n^3)$ because every surviving index occurs at least twice. Expanding about $d/2$ now gives

$$
\begin{aligned}
\mathbb E X^2&=d/4+O(1+r),\\
\mathbb E X^4&=3d^2/16+O\bigl(n(1+r)+r^2\bigr),\\
\mathbb E |X|^6&=O(n^3+r^3).
\end{aligned}
$$

The range outside $|X|\le d/4$ can be handled with the same sixth moment. There $-\log b_d(k)\le d\log2$, and each explicit term of (19) is $O(d)$. Since $d\le4^6 |X|^6/d^5$ outside the central range, increasing the constant makes the remainder bound valid on the entire support.

The expected leading terms of the three corrections are, in order,

$$
\frac{4}{3d^3}\frac{3d^2}{16}
-\frac{2}{d^2}\frac d4+\frac1{4d}
=\frac1{4d}-\frac1{2d}+\frac1{4d}=0 .
$$

The moment bounds leave error $O((1+r)^2/n^2)$, since $d\in\{n-1,n\}$ and $r\le n$ in Lemma 5.2. For a fair binomial $D=B_d$ the mean shift vanishes, $\mathbb E X^2=d/4$ and $\mathbb E X^4=3d^2/16-d/8$. The calculation then gives $h_d=G_d+O(d^{-2})$ independently of any assumption about the other inputs.

**Moving the center.** Put $\theta=\beta-1/2$. The difference of the biased and fair negative log scores is exactly

$$
-D\log(1+2\theta)-(d-D)\log(1-2\theta).
$$

Its expectation is $-4\theta\mathbb E X+2d\theta^2+O(|\mathbb E X||\theta|^3+d\theta^4)$. The two main terms complete the square with $2(\mathbb E X)^2/d$, giving $2(\mathbb E D-d\beta)^2/d$. The error fits the bound above. Finally,

$$
\tfrac12\log(\pi d/2)+2\sigma^2/d
=G_n+\frac{2}{n}(\sigma^2-n/4)+O(n^{-2})
$$

by $d=n$ or $n-1$ and $\sigma^2=d/4+O(1)$. Replacing $d$ by $n$ in the denominator of the squared displacement also stays within the error of (18). This proves Lemma 5.2. ∎

## Appendix B. How much information is lost when intervals overlap?

We prove Lemma 6.3. Think first of fair endpoint inputs. The sum $rB_N+V$ reveals both the number of heads $B_N$ and the uniform displacement $V$. One way to handle small movements inwards is to watch what happens when the count increases by one. We construct a sequence of choices in which this adds exactly one high input at a time. The same construction will bound the entropy cost of unequal coin biases.

### Picking the high inputs in a nested order

For each input, classify a realization as low or high by its nearer endpoint, breaking a tie consistently. Write $p_i$ for the high probability and $d_i=\mathbb E\min(U_i,1-U_i)$. Put $\tau=\sum_i d_i$ and $B=\sum_i(\mathbb E U_i-1/2)^2$, so $\mathcal D=\tau+B\le1/32$. Since $|p_i-\mathbb E U_i|\le d_i$,

$$
|p_i-1/2|\le\tau+\sqrt B<1/4,\qquad
\sum_i(p_i-1/2)^2\le2B+2\tau^2 .
$$

In particular every $p_i$ lies in $[1/4,3/4]$. Sample a low and a high location for each input from its two conditional laws, independently across inputs. Toss independent coins of biases $p_i$ to choose between the sampled locations. Let $J$ count high choices. Given $J=k$, the selected set $A$ of size $k$ has probability proportional to $\prod_{i\in A}v_i$, where $v_i=p_i/(1-p_i)\in[1/3,3]$.

Nested couplings of this kind are related to stochastic covering [12]. We need a quantitative bound on the probability that a particular index enters at a particular step, so we give the construction.

We can draw a random chain $A_0\subset A_1\subset\cdots\subset A_N$, independently of $J$ and the locations, with exactly these conditional laws at its successive levels. Moreover each given index has probability at most $9/N$ of entering at any given step.

To verify this, let $e_k$ denote the sum of the products of the odds over $k$-element sets, with $e_0=1$ and out-of-range terms zero. A superscript $(-i)$ omits index $i$. Its probability of inclusion at level $k$ is $v_i e_{k-1}^{(-i)}/e_k$. Subtracting its probability at level $k-1$ gives

$$
\delta_{i,k}=
\frac{v_i[(e_{k-1}^{(-i)})^2-e_{k-2}^{(-i)}e_k^{(-i)}]}{e_{k-1}e_k}\ge0 .
$$

In fact every monomial in the bracket has nonnegative coefficient. In $e_j^2$, a monomial with $b$ repeated indices has coefficient $\binom{2(j-b)}{j-b}$, counting the ways to split the indices that occur once. In $e_{j-1}e_{j+1}$ its coefficient is $\binom{2(j-b)}{j-b-1}$, no larger.

For two consecutive levels, couple the inclusion indicators of the first index monotonically, as their probabilities are ordered. If it enters, the two remaining sets have the same required size and law, so take them identical. If the indicators agree, the remaining sizes differ by one, so use induction on the number of indices. This constructs a nested coupling for each two adjacent levels. Following their conditional transition probabilities gives the whole chain.

In this chain $\delta_{i,k}$ is the chance that index $i$ enters at step $k$. Swap two indices $i,j$ in the numerator. Each pair of corresponding terms differs by a factor of at most 9, since the odds outside the bracket have exponent one and the other has exponent zero, one or two. Hence $\delta_{i,k}\le9\delta_{j,k}$, and summing over $j$ proves the bound.

### Bounding the overlap loss

Let $a_i$ be the distance between the two sampled locations divided by $r$, and put $D'=\sum_i(1-a_i)$. Since each side has probability at least $1/4$, $\mathbb E D'\le4\tau$. The summands of $D'$ are independent and lie in $[0,1]$, so $\mathbb E[(D')^2]\le\mathbb E D'+(\mathbb E D')^2\le4\tau+16\tau^2$.

Let $C$ record the chain and the locations. Using $A_J$ to choose the high locations has exactly the required joint law of the inputs. Conditional on $C$ and $J=k$, the output $Z$ is uniform on an interval of $r$ consecutive integers. When index $i$ enters the chain, the interval moves right by $ra_i$. The overlapping fraction of these two consecutive intervals is $1-a_i$.

For instance, in Figure 3 take $r=5$ and three low/high pairs $(0,5),(0,4),(1,5)$. Suppose the inputs switch to their high positions in this order. The left endpoints of the intervals are $1,6,10,14$. Seeing 10 leaves two possible counts, because it could be $6+4$ or $10+0$. Seeing 11 determines the count exactly.

![Four consecutive levels of a nested chain. Sums 10 and 14 occur at two levels, and all other sums at only one.](figures/overlapping-cells.png)

*Figure 3. Where the count can be lost.* Each row shows the five possible outputs at one level of the chain. The two shaded columns identify all ambiguous outputs. This example illustrates the geometry at fixed locations, before averaging over locations or the chain.

If an output in the level-$k$ interval belongs to any other interval, it must belong to at least one of its two neighbors because the left endpoints are ordered. Across $l$ levels the displacement is at least $r(l-D')$. Thus any one output belongs to at most $D'+2$ intervals. The conditional entropy of $J$ given the output and $C$ is zero outside overlaps and at most $\log(D'+2)$ on them. For fixed locations and a fixed $k$, averaging over the chain bounds the sum of the two neighboring overlap fractions by $18D'/N$. Hence

$$
\begin{aligned}
H(J\mid Z,C)&\le\frac{18}{N}\mathbb E[D'\log(D'+2)]\\
&\le\frac{18}{N}\left[4(\log 2+1/2)\tau+8\tau^2\right].
\end{aligned}
$$

We used $\log(2+x)\le\log 2+x/2$. By independence of $J$ and $C$, the chain rule gives

$$
H(Z)\ge H(Z\mid C)=\log r+H(J)-H(J\mid Z,C).
$$

### Bounding the cost of unequal biases

We still need to compare $H(J)$ with $h_N$. The chain gives a short way to see why each averaging step costs a factor $1/N$. Write $p(k)=\Pr(J=k)$. Since $p(k)$ is proportional to $e_k$,

$$
R_k=(k+1)\frac{p(k+1)}{p(k)}
=\mathbb E\sum_{i\notin A_k} v_i .
$$

Each set of size $k+1$ is counted $k+1$ times in this formula. One index leaves the sum when we go to level $k+1$. Consequently $0\le R_k-R_{k+1}\le3$ and $R_{k+1}\ge(N-k-1)/3$. For $0\le k\le N-2$,

$$
0\le\log\frac{p(k+1)^2}{p(k)p(k+2)}
=\log\frac{k+2}{k+1}+\log\frac{R_k}{R_{k+1}}
\le\frac1{k+1}+\frac9{N-k-1}.
$$

Average two biases while holding their sum fixed. If $L$ is the count from the remaining $N-2$ coins, increasing the product of the two biases by $ds$ changes the three conditional probabilities of $L,L+1,L+2$ by $ds,-2ds,ds$. Differentiating entropy with respect to the product therefore gives exactly the expectation of the logarithm above at $k=L$. Throughout this step the biases stay in $[1/4,3/4]$. We have

$$
\mathbb E\frac1{L+1}=\int_0^1\mathbb E x^L\,dx
\le\int_0^1(3/4+x/4)^{N-2}\,dx\le\frac4{N-1}.
$$

Counting failures gives the same bound for $\mathbb E[1/(N-1-L)]$. Thus the entropy increase is at most $40/(N-1)$ times the increase of the product.

Write $\bar p$ for the average bias. Average extreme biases repeatedly, as in Section 2.5. The sum of the product increases is exactly $\tfrac12\sum_i(p_i-\bar p)^2$, because twice each increase is the decrease in the sum of squared deviations. Consequently

$$
H(J)\ge H(\operatorname{Bin}(N,\bar p))-\frac{20}{N-1}\sum_i(p_i-\bar p)^2.
$$

### Moving the common bias to one half

Put $F(p)=H(\operatorname{Bin}(N,p))$ and $q=1-p$. We show that $F''(p)$ is bounded below by a constant independent of $N$ on $[1/4,3/4]$. This matters because the two terms in $F(p)=N H(\operatorname{Bern}(p))-\mathbb E\log\binom{N}{B_{N,p}}$ separately have curvature of order $N$, where $B_{m,p}$ is a binomial count of bias $p$.

Differentiating a binomial expectation once replaces its test by the first forward difference and reduces the number of trials by one, with the original number of trials as a multiplier. This follows by differentiating the product law in each coin separately. Apply it twice, writing $L=B_{N-2,p}$, to obtain

$$
F''(p)=-\frac N{pq}+N(N-1)\mathbb E
\left[\log\left(1+\frac1{L+1}\right)+
\log\left(1+\frac1{N-1-L}\right)\right].
$$

The first expected logarithm is at least $\mathbb E[1/(L+2)]\ge1/((N-2)p+2)$, by $\log(1+x)\ge x/(1+x)$ and Jensen's inequality. The second has the same bound with $q$ in place of $p$. Since

$$
\frac Np-\frac{N(N-1)}{(N-2)p+2}
=\frac{N(2-p)}{p((N-2)p+2)}\le\frac2{p^2},
$$

we get $F''(p)\ge-2/p^2-2/q^2$. Symmetry gives $F'(1/2)=0$. On the indicated interval $F''\ge-64$, so Taylor's theorem gives $F(\bar p)\ge h_N-32(\bar p-1/2)^2$.

Combining the two bounds for the count and using $20/(N-1)\le40/N$ gives

$$
h_N-H(J)\le\frac{40}{N}\sum_i(p_i-1/2)^2
\le\frac{80}{N}(B+\tau^2).
$$

Add the overlap loss. After multiplication by $N$ the total loss is at most $80B+72(\log 2+1/2)\tau+224\tau^2$. Since $\tau\le1/32$, this is at most $100(B+\tau)=100\mathcal D$. This proves Lemma 6.3. ∎

## Proofs, supplementary results and authorship

The analytical arguments above establish Theorems 1.1–1.3. The accompanying Lean 4 project formalizes their three statements, including the equality cases and the three stability bounds. The declarations are named `theorem_1_1`, `theorem_1_2` and `theorem_1_3` in the namespace `BoundedSumEntropy`. The project fixes Lean and mathlib at version 4.34.0. The transitive axiom audit for these declarations reports propositional extensionality, classical choice and quotient soundness.

The formal audit concerns the statements of Theorems 1.1–1.3. The routes to them in Lean and in the text sometimes differ. Propositions 2.4, 2.5, 3.3, 6.4, 7.1, 8.1, 8.2 and 8.3 are proved in the text. Supplement F.1 gives separate computer-assisted proofs of the exact Shannon value for $(n,r)=(3,3),(3,4),(3,5),(4,3)$. Its C++ verifier covers products of probability simplices by rigorous inequalities on successively smaller regions. None of the three main theorems relies on that search.

This is an anonymous manuscript for review. GPT-6.2 Astra was used to develop the original mathematical arguments, manuscript and computational verification materials. GPT-6.2 Sol and Gemini 4 Neon were used to complete the Lean formalization. OpenAI Codex was used for the revisions in version 1.2, including the additional arguments, worked examples and figures.

## References

1. M. Kovačević, “On the maximum entropy of a sum of independent discrete random variables,” *Theory of Probability and Its Applications* **66** (2021), 482–487. [DOI](https://doi.org/10.1137/S0040585X97T99054X), [preprint](https://arxiv.org/abs/2008.01138)
2. M. Kovačević, “Maximum entropy of sums of independent ternary random variables,” *Statistics & Probability Letters* **238** (2026), 110867. [DOI](https://doi.org/10.1016/j.spl.2026.110867), [preprint](https://arxiv.org/abs/2605.11831)
3. L. A. Shepp and I. Olkin, “Entropy of the sum of independent Bernoulli random variables and of the multinomial distribution,” in *Contributions to Probability*, Academic Press, 1981, 201–206. [DOI](https://doi.org/10.1016/B978-0-12-274460-0.50022-9)
4. D. J. Kleitman, “On a combinatorial conjecture of Erdős,” *Journal of Combinatorial Theory* **1** (1966), 209–214. [DOI](https://doi.org/10.1016/S0021-9800%2866%2980027-3)
5. E. Ordentlich, “Maximizing the entropy of a sum of independent bounded random variables,” *IEEE Transactions on Information Theory* **52** (2006), 2176–2181. [DOI](https://doi.org/10.1109/TIT.2006.872858)
6. Y. Yu, “Maximum entropy for sums of symmetric and bounded random variables: A short derivation,” *IEEE Transactions on Information Theory* **54** (2008), 1818–1819. [DOI](https://doi.org/10.1109/TIT.2008.917660)
7. P. Jacquet and W. Szpankowski, “Entropy computations via analytic depoissonization,” *IEEE Transactions on Information Theory* **45** (1999), 1072–1081. [DOI](https://doi.org/10.1109/18.761251)
8. P. Mateev, “On the entropy of the multinomial distribution,” *Theory of Probability and Its Applications* **23** (1978), 188–190. [DOI](https://doi.org/10.1137/1123020)
9. J. M. Steele, “An Efron–Stein inequality for nonsymmetric statistics,” *The Annals of Statistics* **14** (1986), 753–758. [DOI](https://doi.org/10.1214/aos/1176349952)
10. G. Ajjanagadde and Y. Polyanskiy, “Adder MAC and estimates for Rényi entropy,” in *53rd Annual Allerton Conference on Communication, Control, and Computing*, 2015, 434–441. [DOI](https://doi.org/10.1109/ALLERTON.2015.7447036), [author's copy](https://people.lids.mit.edu/yp/homepage/data/addermac_allerton.pdf)
11. C. P. Hughes and A. Nikeghbali, “The zeros of random polynomials cluster uniformly near the unit circle,” *Compositio Mathematica* **144** (2008), 734–746. [DOI](https://doi.org/10.1112/S0010437X07003302)
12. R. Pemantle and Y. Peres, “Concentration of Lipschitz functionals of determinantal and other strong Rayleigh measures,” *Combinatorics, Probability and Computing* **23** (2014), 140–160. [DOI](https://doi.org/10.1017/S0963548313000345), [preprint](https://arxiv.org/abs/1108.0687)

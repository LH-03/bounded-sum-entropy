# Finite certificates and the continuous problem

Anonymous companion to *Maximum Shannon entropy for bounded integer sums with many summands*, version 1.2, 12 December 2026.

For three inputs on seven symbols the paper gives a narrow interval in bits. On six symbols we can determine the maximum exactly. What changes? The analytic estimates are valid in both cases. At six symbols a finite subdivision, using those estimates to discard entire regions of probability space, has been completed.

F.1 explains the four completed certificates. F.2 supplies the sharper exclusion needed at six symbols. F.3 and F.4 describe why one fewer symbol on the last input links discrete and continuous problems. F.5 treats the different problem of prescribing a uniform residue for the **sum**.

We use $M_{n,r},h_d,A_d,Z_{n,r},U_i=X_i/r,J$ and $K$ as in [the manuscript](../paper.md). Entropies are in nats unless bits are specified.

## F.1. Four unrestricted finite cases

**Proposition F.1.** The maximum is $M_{n,r}=\log Z_{n,r}$, with the unique configuration of (2) up to permutation, in each of the following cases.

| $n$ | $r$ | Maximum in bits, rounded | Cells in a completed run | Maximum depth |
|---:|---:|---:|---:|---:|
| 3 | 3 | 3.196352874279 | 275,585 | 60 |
| 3 | 4 | 3.584338649772 | 22,791,959 | 92 |
| 3 | 5 | 3.889788837229 | 16,119,795 | 126 |
| 4 | 3 | 3.473127015780 | 56,979,747 | 87 |

### The face where subdivision can stop

The unknowns are real probabilities. Even a very fine finite list of rational trials cannot certify a maximum over these simplices. Instead, we look for inequalities that hold on a whole cell. We first identify a face on which the problem has an analytic solution.

Suppose at most two inputs can use interior symbols. All other inputs contribute an independent sum of endpoint coins to the quotient without changing the residue. Focus on the two unrestricted inputs. In a nonzero row their quotient takes values 0 and 1. In row zero let the three unnormalized masses be $a,b,c$ in order. If $p,q$ denote the two input laws, then

$$
a=p_0q_0,\qquad c=p_rq_r,\qquad
b\ge p_0q_r+p_rq_0\ge2\sqrt{ac}.
$$

Thus $a+bz+cz^2$ has real nonpositive roots whenever it is quadratic. After normalization it is the probability polynomial of a sum of two independent coins. Degrees below two and a root at zero allow deterministic coins. Ignore any row of mass zero.

Restoring the remaining coins gives at most $d_j$ coins in row $j$, where $d_0=n$ and $d_j=n-1$ otherwise. The fair-coin maximum bounds the conditional entropy by $h_{d_j}$. Optimize the row masses as in Section 1.1. Equality forces the candidate output in every row, and the zero at $\exp(i\pi/r)$ in Section 7.3 identifies its input factors. This is also the face covered by [Kovačević, Theorem 2.3](https://arxiv.org/abs/2008.01138).

### How a cell is certified

A cell is a product of simplices, one for each input. An output law in it is a convex combination of the output laws at tuples of vertices. This follows by expanding each input as a mixture of vertices and distributing the convolution. It allows a finite number of tests per cell.

1. **Use the symmetries.** Order inputs by increasing total interior mass. Simultaneous reflection also allows $p_0\ge p_r$ for the first input. Its starting simplex has the vertex $e_r$ replaced by $(e_0+e_r)/2$. A cell incompatible with the ordering can be discarded.
2. **Exclude low entropy.** For any positive probability vector $q$, the score $-\sum_s p_s\log q_s$ bounds $H(p)$ from above and is linear in $p$. If it is strictly below an achieved entropy at every vertex tuple, the whole cell is excluded. For the lower bound the verifier uses fair endpoint inputs and an explicit rational last law. Its unnormalized weights per endpoint and per interior symbol are respectively $6204,10000$ for three users and $5821,10000$ for four. Even a slightly suboptimal feasible law suffices for this comparison.
3. **Force a symbol to have zero mass.** This is useful near an optimum where a strict entropy gap may be impossible. Let $p_{-i}$ denote the output of the other inputs, and $l_s,u_s$ the extreme vertex probabilities of the full output at $s$. When every $l_s>0$, shifting probability from symbol $j$ to symbol $k$ of input $i$ increases entropy at the rate displayed below.
4. **Use F.2 for six symbols.** A lower bound on the mean and rounding losses can rule out the entire cell. All remaining cells are bisected along an edge through its midpoint. The two daughter simplices cover the parent.

The derivative in step 3 is

$$
\sum_s p_{-i}(s)\,[\log p(s+j)-\log p(s+k)].
$$

Replace the bracket by $\log l_{s+j}-\log u_{s+k}$ and minimize the resulting linear functional over vertex tuples of the other users. If the answer is positive, a global maximizer anywhere in the cell must assign zero to $j$. The improving move need only be feasible in the original probability simplex. It may leave the current cell. Because the coordinate is nonnegative, its zero face is spanned exactly by the current vertices having zero in that coordinate. If there are none, discard the cell. Otherwise continue on this lower-dimensional face.

### What the machine checks

The [C++17 verifier](../verification/certify_finite.cpp) can use floating point to suggest a separating law. Acceptance uses integer enclosures. The vertex probabilities have denominators $2^{16}$ and $2^{14}$ for three and four users, respectively. A bisection that would leave the chosen mesh stops the computation as incomplete.

Natural logarithms are bounded in units of $2^{-24}$. After range reduction, the table uses the expansion of $2\operatorname{atanh}z$ through degree 31 with $0\le z\le1/3$. The tail is at most $2(1/3)^{33}/(33(1-1/9))$, smaller than one unit. The residual factor is enclosed using $x/(1+x)\le\log(1+x)\le x$ for $x\ge0$. Outward rounding preserves the direction of the comparisons.

A successful run checks both the number of nodes and the leaf count against the number of splits. Every surviving possible maximizer is on an analytic face. The candidate exists, so the face calculation proves the value and all equality cases. See the [commands and run counts](../verification/README.md) for reproduction.

## F.2. An explicit three-user bound

**Proposition F.2.** For every $r\ge2$,

$$
0\le M_{3,r}-\log Z_{3,r}<0.0375\log 2 .
$$

[Proposition 8.1](../paper.md#proposition-8-1) proves the bound. We record the terms that matter to the certificate. Put $\mu_i=\mathbb E U_i$, $p=(\mu_1+\mu_2+\mu_3)/3$, $g(t)=t(1-t)$ and $W=\sum_i\mathbb E g(U_i)-\mathbb E g(\{T\})$, with $T=\sum_i U_i$. For $0<\lambda\le3/2$ define $N_r(\lambda)=r+1+2(1-e^{-\lambda})/(e^{\lambda/r}-1)$. Equation (25) in the paper gives

$$
\begin{aligned}
H(S)\le{}&\log N_r(\lambda)+\lambda/4-(9/2-3\lambda)(p-1/2)^2\\
&-\frac{\lambda}{2}\left(\sum_i(\mu_i-p)^2+W\right).
\end{aligned}
\tag{F1}
$$

### Two inputs cannot both spend too much time far from the ends

Let $D_i=\mathbb E\min(U_i,1-U_i)$. Merging inputs $i$ and $j$ first in Lemma 2.3 gives

$$
\frac W2\ge\mathbb E\min(U_iU_j,(1-U_i)(1-U_j))\ge D_iD_j .
$$

The last step uses independence. With $\lambda=\log(9/4)$, the proof of Proposition 8.1 bounds $\log N_r(\lambda)+\lambda/4-\log Z_{3,r}$ by less than $0.025974$ nats. If two of the $D_i$ were at least $0.18$, their contribution $\lambda D_iD_j$ would exceed $0.02627$ nats. Thus every system reaching the candidate has at most one such input, uniformly over all alphabet sizes.

### Why the cutoff in the six-symbol code is 29/1000

Use $r=5,\lambda=1$. The two quadratic penalties in (F1) combine to give $\tfrac12\sum_i(\mu_i-1/2)^2$. Consequently any system reaching the candidate must satisfy

$$
\sum_i(\mu_i-1/2)^2+W
\le 2\big[\log N_5(1)+1/4-\log Z_{3,5}\big]<29/1000 .
$$

The strict inequality is equivalent to $e^{471/2000}N_5(1)<8/3^{3/4}+8\sqrt2$. To check it one can use $e^{471/2000}<1.265542$, $e^{-1/5}<0.818731$, $3^{3/4}<2.279508$ and $\sqrt2>1.414213$. In this comparison $N_5(1)=6+2\sum_{j=1}^5(e^{-1/5})^j$.

For each cell the verifier first encloses the three means by their vertex ranges and lower-bounds $D_i$ at vertices. For a sharper lower bound on each pair it fixes the second symbol, minimizes the expected minimum in the pair bound over the first input's vertices, and then averages these lower bounds at the second input's vertices. Allowing the first minimizer to depend on the second symbol can only lower the result. This gives a valid exclusion even if those separate minima cannot be reached simultaneously.

## F.3. An exact finite test for the continuous conjecture

Write $m=n-1$. In the full model all inputs can use $0,\ldots,r$. In the short model the last input loses only its final symbol $r$. Write $N_{n,r}$ for its optimum. Let $C_n$ be the supremum of the differential entropy of a sum of $n$ independent $[0,1]$ inputs whose sum has a density. Individual inputs may have atoms.

**Proposition F.3.** For each $n\ge2$,

$$
C_n=\sup_{r\ge2}(N_{n,r}-\log r)
    =\lim_{r\to\infty}(N_{n,r}-\log r)
    =\lim_{r\to\infty}(M_{n,r}-\log r).
$$

At a fixed $r$, $N_{n,r}-\log r$ is exactly the continuous optimum with only the first $m$ inputs restricted to the grid of mesh $1/r$. In particular $C_n=h_m$ holds if and only if $N_{n,r}=\log r+h_m$ for every $r\ge2$.

The proof is now in [Proposition 8.2](../paper.md#proposition-8-2). The missing symbol is essential to the exact identity at a fixed mesh. A unit interval of noise added to the short last input stays in $[0,r]$ and turns each possible sum into a separate cell. With a full last input, the same operation needs space up to $r+1$.

### How one short counterexample would propagate

Suppose the short sum $S$ has entropy $\log r+h_m+\varepsilon$ with $\varepsilon>0$. For any integer $q\ge1$ multiply the first $m$ inputs by $q$ and replace the last by $qX_n+V$ with $V$ independent uniform on $0,\ldots,q-1$. This input has maximum $q(r-1)+(q-1)=qr-1$. The output $qS+V$ identifies $S$ and $V$ separately, so its entropy increases by $\log q$.

The new system already beats the short candidate at span $qr$. It also beats the full candidate as soon as

$$
qr A_m(e^\varepsilon-1)>A_n-A_m .
$$

In particular, improving the short formula at a single mesh would disprove the full formula for infinitely many spans at the same number of inputs. A full-alphabet violation need not give a short violation by this argument.

## F.4. Refining a grid without changing the ordinary laws

**Proposition F.4 (fixed grid input laws).** Fix the law $R$ of the sum of the first $m$ inputs. Denote by $L_R$ and $S_R$ the best entropies after adding one independent input from the full and short alphabets, respectively. Dilate those same $m$ inputs by an integer $q\ge1$ and let the last input choose freely from $0,\ldots,qr$. The best entropy is

$$
\log\!\left(e^{L_R}+(q-1)e^{S_R}\right).
$$

*Proof.* The last input determines the output residue modulo $q$. In row zero it has $r+1$ choices $0,q,\ldots,qr$. In any other row $j$ it has exactly $r$ choices $j,j+q,\ldots,j+(r-1)q$. Subtracting the residue and dividing by $q$ reduces these conditional problems to the original full and short optimizations. The last input law can be chosen independently within each row. As in Section 1.1, the best row weights are proportional to the exponentials of the optimal conditional entropies. ∎

For example, if $q=2$ there is one full and one short row. The optimal probability of an even output is $e^{L_R}/(e^{L_R}+e^{S_R})$. It need not be $1/2$.

### Ordinary inputs with three equally spaced choices

First take $r=2$ in the short problem. Its exact maximum is $\log2+h_m$. For strictly positive weights each ordinary input has a quadratic probability polynomial with roots in the open left half-plane. The last input has a linear polynomial with a negative root. By the Hermite–Biehler theorem the even- and odd-coefficient polynomials of their product have only nonpositive real zeros. Each has degree at most $m$. After normalization, each is the probability polynomial of a sum of at most $m$ coins. The entropy of the quotient conditional on parity is therefore at most $h_m$. The parity contributes at most $\log2$ and the endpoint construction attains both bounds. Continuity covers zero weights. This is the short version of [Kovačević's ternary argument](https://arxiv.org/abs/2605.11831).

Consequently, for any integer $q\ge1$, the full conjectured value holds when the first $m$ users may choose $0,q,2q$ and the last may choose any symbol in $0,\ldots,2q$. Indeed $e^{L_R}\le A_n+A_m$ by the full ternary theorem and $e^{S_R}\le2A_m$ by the preceding paragraph. Proposition F.4 gives a total of at most $A_n+(2q-1)A_m$ after exponentiating, with equality attainable by the ordinary fair endpoint inputs.

## F.5. Three and four inputs with a uniform total residue

**Proposition F.5.** If $n=3$ or $4$ and $J=S\bmod r$ is uniform, then

$$
\max H(S)=\log r+\frac{h_n+(r-1)h_{n-1}}r.
$$

Equality requires $n-1$ fair endpoint inputs and one input assigning $1/r$ to each interior symbol and $1/(2r)$ to each endpoint, up to permutation.

The hypothesis applies to the sum. For example, modulo 8, inputs uniform on $\{0,2,4,6\}$ and $\{0,1\}$ already produce a uniform residue together. Neither does so alone.

The continuous proof in [Proposition 8.3](../paper.md#proposition-8-3) has only rows of length $n$. Here row zero contains $n+1$ possible values. Its entropy has a different dependence on variance, and for $n=4$ an extra dependence on the two extreme probabilities. We will pay for these differences using two quantities that the basic variance inequality discards.

### F.5.1. What the variance deficit records

Let $w=1/r$, $P_j=\mathcal L(K\mid J=j)$, $V_j=\operatorname{Var}P_j$ and

$$
G=\frac{n-1+w}{4}-\sum_j wV_j,\qquad
a=\Pr(\text{all inputs take endpoints}).
$$

By [Proposition 3.3](../paper.md#proposition-3-3), $G\ge0$ with the equality case stated above. All-endpoint outcomes belong to row zero, so $a\le w$. The difference $w-a$ is the mass of exact integer hits involving at least one interior input.

Let $\rho_i$ be the residue law of input $i$, and $\rho_{-i}$ that of the other inputs' sum. Weight the residue law of $X_i$ by $U_i-1/2$ and take its even part. That is, on the cyclic group of order $r$ put

$$
u_i(j)=\mathbb E[(U_i-1/2)\mathbf{1}_{\{X_i\bmod r=j\}}],
\quad v_i(j)=\tfrac12[u_i(j)+u_i(-j)] .
$$

Define $z_i=(v_i*\rho_{-i})(0)$ and $B_0=r\sum_i z_i^2$. We claim

$$
G\ge(w-a)/2+B_0 .
\tag{F2}
$$

The two costs have separate origins. Reflect each input independently as in Lemma 3.1. The residue of the sum remains uniform. If all inputs use endpoints then the symmetric rounding loss is zero. In every other configuration of distances from the center, the noise argument of Lemma 2.2 charges at least half the probability of an integer hit. Since $a$ is unchanged by reflection, (14) of the paper gives $\widetilde G\ge(w-a)/2$.

To recover $B_0$, use total variance and Parseval on uniform residues to write

$$
G=\frac{n-1+w}{4}-\operatorname{Var}T+
\sum_{k=1}^{r-1}\left|\mathbb E[(T-\mathbb E T)e^{2\pi i kT}]\right|^2 .
$$

The difference in the unconditional variance terms between $G$ and $\widetilde G$ is $\sum_i(\mathbb E U_i-1/2)^2$. These are exactly the squared zero-frequency coefficients of $v_i*\rho_{-i}$, using the transform $\widehat u(k)=\sum_j u(j)e^{2\pi i k j/r}$.

For a nonzero residue frequency, put $\phi_i(t)=\mathbb E e^{it(U_i-1/2)}=c_i(t)+\mathrm i s_i(t)$. At $t=2\pi k$ the product of the $\phi_i$ is zero. The modulus of its derivative is exactly that of the Fourier moment in the last display. Reflection replaces each factor by $c_i$. If two factors vanish, both derivatives vanish and so do the relevant convolution coefficients. With a unique zero at index $i$, the difference of the squared derivative moduli is

$$
(c_i'^2+s_i'^2)\prod_{\ell\ne i}|\phi_\ell|^2
-c_i'^2\prod_{\ell\ne i}c_\ell^2
\ \ge\ s_i'^2\prod_{\ell\ne i}|\phi_\ell|^2.
$$

The right side is $|\widehat{v_i*\rho_{-i}}(k)|^2$ because $s_i'(2\pi k)=(-1)^k\widehat v_i(k)$. Every other index has a vanishing factor in its complementary product. Sum over frequencies, including zero. Parseval yields $G-\widetilde G\ge r\sum_{i,j}[(v_i*\rho_{-i})(j)]^2$. Keeping only $j=0$ proves (F2).

### F.5.2. How much of row zero consists of endpoint coins?

Let $\delta=(w-a)/w$ and let $d_i'$ be the bias of the endpoint coin of input $i$ minus $1/2$, set to zero if the endpoint event is empty. When $\delta<1/16$ we need the following estimate,

$$
a\sum_i(d_i')^2\le \frac85 B_0+\frac n{20}(w-a).
\tag{F3}
$$

For each $i$ the total residue is uniform both with the original residues and when just the residue of $X_i$ is negated. Indeed every nonconstant frequency has a vanishing factor, and conjugation preserves its zeros. The two experiments retain the same weight $U_i-1/2$ in the definition of $v_i$. The all-endpoint event contributes $a d_i'$ in both experiments. The remaining row-zero mass is $w-a$, so $z_i=a d_i'+(w-a)e_i$ for some $|e_i|\le1/2$. Consequently

$$
a(d_i')^2\le \frac{3z_i^2}{2a}+\frac{3(w-a)^2}{4a}
\le \frac85 r z_i^2+\frac{w-a}{20}.
$$

The last inequalities use $w/a\le16/15$ and $(w-a)/a\le1/15$. Sum over $i$ to get (F3).

### F.5.3. The entropy of the exceptional row

For $d=2,3,4$ put

$$
\beta_2=\log 2,\quad\beta_3=\tfrac12\log 3,\quad\beta_4=\log(3/2),
\qquad \eta_2=\eta_3=0,\quad\eta_4=\log(32/27).
$$

On its support, $-\log b_d(k)$ equals a constant plus $\beta_d(k-d/2)^2+\eta_d\mathbf{1}_{\{k\in\{0,d\}\}}$. For a law $P$ there, the exponential tilt in Proposition 8.3 gives $D(P\Vert b_d)\ge 2(\mathbb E_P K-d/2)^2/d$. Since $\beta_d<2/d$, subtracting the divergence from cross-entropy gives

$$
H(P)-h_d\le\beta_d(\operatorname{Var}P-d/4)
+\eta_d[P(\{0,d\})-2^{1-d}].
\tag{F4}
$$

Set $\beta=\beta_{n-1}$. In the nonzero rows the last term vanishes. Adding the rows shows that the entropy excess over the claimed bound is at most $-\beta G+R_0$, where

$$
R_0=w[H(P_0)-h_n-\beta(V_0-n/4)] .
$$

It remains to control this **one** correction. We distinguish two cases according to how row zero was produced.

**At least a sixteenth of row zero involves interior inputs.** Here $\delta\ge1/16$ and (F2) gives $G\ge w/32$. A bound that ignores the detailed structure of row zero now suffices. For any integer law $P$ with a finite second moment, compare with the mass proportional to $e^{-\beta(k-\mathbb E_P K)^2}$. As in Lemma 2.1, Poisson summation gives

$$
H(P)-\beta\operatorname{Var}P
\le\tfrac12\log(\pi/\beta)
+\log\left(1+\frac{2e^{-\pi^2/\beta}}{1-e^{-3\pi^2/\beta}}\right).
$$

The denominator bounds the tail by a geometric series using $(k+1)^2-k^2\ge3$ for $k\ge1$. Subtract $h_n-\beta n/4$ from the right side. Using $h_3=\log8-\tfrac34\log3$ and $h_4=\log8-\tfrac38\log6$ gives the following strict bounds.

| $n$ | Upper bound on $R_0/w$ | Lower bound on $\beta/32$ |
|---:|---:|---:|
| 3 | 0.0201 | 0.0216 |
| 4 | 0.0138 | 0.0171 |

Thus $R_0<\beta G$ in this case.

**More than fifteen sixteenths of row zero comes from endpoints.** Conditional on row zero the endpoint component has weight $a/w$. Its count is a sum of independent coins. The variance of a mixture is at least its average component variance, so

$$
w(n/4-V_0)\le(n/4)(w-a)+a\sum_i(d_i')^2 .
$$

Put $D=\sum_i(d_i')^2\le1$. For $n=4$ only the endpoint component can produce either extreme. Write $a_i=1/2+d_i'$. In that component the probability of the two extremes is

$$
\prod_i a_i+\prod_i(1-a_i)=1/8+\tfrac12\sum_{i<j}d_i'd_j'+2\prod_i d_i'.
$$

The pair term is at most $3D/4$, and the last term at most $D^2/8\le D/8$. Hence $w[P_0(\{0,4\})-1/8]\le7aD/8$.

Set $\Delta=\beta-\beta_n$ and $c=\Delta+7\eta_n/8$. By (F4) and then (F3),

$$
R_0\le(n\Delta/4)(w-a)+caD
\le[n\Delta/4+nc/20]\,(w-a)+(8c/5)B_0 .
$$

Both coefficients are strictly smaller than the corresponding ones $\beta/2,\beta$ in $\beta$ times (F2). For $n=3$ they are below $0.130,0.231$, respectively. For $n=4$ they are below $0.203,0.469$. Thus $R_0<\beta G$ whenever $G>0$, including when both terms in (F2) vanish.

The only remaining possibility for equality is $G=0$. Proposition 3.3 fixes all input laws, and substituting those laws gives the claimed value. ∎

The [Chinese derivation](further-proofs-zh.md) uses the earlier label Theorem K and gives further consequences for individual input laws.

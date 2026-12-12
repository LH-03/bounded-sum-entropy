# Rare interior symbols and a common inward step

Anonymous companion to *Maximum Shannon entropy for bounded integer sums with many summands*, version 1.2, 12 December 2026.

A distribution can be close to the endpoints in two different ways. On $\{0,\ldots,1000\}$ a user might send 500 once in a thousand trials. Another might always send 1 or 999. Their mean distances to the nearest endpoint, in units of the alphabet span, are $0.0005$ and $0.001$. Their probabilities of using the interior are $0.001$ and 1. A point close to an endpoint can still change the residue on every trial.

- B.1 handles **rare interior choices**. It works at each fixed number of users, with a probability threshold independent of the span.
- B.2 handles **small moves that need not be rare**. For three users it allows two of them to take a common step inwards from either endpoint. It combines a finite numerical proof with an argument transferring the same inequalities to a finer grid.
- B.3 changes the hypothesis. If one input law is close enough to a particular family, the other inputs are completely unrestricted.

Each statement stands separately from the proof of Theorem 1.1. In B.1 and B.2 we distinguish $m=n-1$ ordinary inputs from the last, free input. All inputs are independent. Put $h_j=H(\operatorname{Bin}(j,1/2))$ and $A_j=e^{h_j}$ as in [the paper](../paper.md).

| Model | Ordinary choices | Free choices | Candidate entropy |
|---|---|---|---|
| Full | $0,\ldots,r$ | $0,\ldots,r$ | $\log Z_{n,r}$ |
| Short | $0,\ldots,r$ | $0,\ldots,r-1$ | $\log r+h_m$ |
| Continuous | $[0,1]$ | $[0,1]$ | $h_m$ for differential entropy |

## B.1. An alphabet-uniform local theorem

**Proposition B.1.** For each fixed $n\ge3$ there is $\epsilon_n>0$ with the following property. If the sum $t$ of the probabilities that the ordinary inputs are strictly interior is at most $\epsilon_n$, then the candidate entropy in the table is the maximum. In the continuous case the sum must have a density. Equality requires fair ordinary endpoint coins and respectively the free law (2), the uniform short law or the uniform continuous law. The same $\epsilon_n$ works for every $r\ge2$.

The point of the statement is that it makes no initial assumption on how an ordinary input splits its endpoint mass, nor on the law of the free input. We first handle ordinary inputs close to fair endpoint coins. The last step will show that any competing system with small $t$ must already have this property.

### B.1.1. How one weight vector bounds every free law

Let $R$ be the law of the ordinary sum. For a function $g$ of the total define

$$
Tg(x)=\int g(s+x)\,dR(s).
$$

Here a *row* means a fixed choice $x$ of the free input. This differs from the residue rows in the main paper. If positive output weights $z$ satisfy $T\log z(x)\ge0$ in every row, then **every** free-input law has output entropy at most $\log\sum z$. Indeed, comparing its output $P$ with the probability law $z/\sum z$ gives

$$
H(P)\le\log\sum z-\mathbb E_P\log z(S)
=\log\sum z-\mathbb E[T\log z(X_n)] .
$$

It is enough to find one set of weights whose total mass fits the candidate budget. The same observation works with densities and integrals.

Let $e$ be the fair endpoint law, $P_i$ the ordinary input laws, $\nu_i=P_i-e$ and $\eta=\sum_i\|\nu_i\|_1$, using the sum of absolute masses. Initially assume $\eta$ is small. Use $R_0=e^{*m}$ and $T_0$ for the fair comparison. Fix unnormalized free weights $w$ equal to $A_m$ at each interior symbol and $A_n/2$ per endpoint in the full model. In the short model use $w(x)=A_m$ throughout. Define

$$
\begin{aligned}
Z&=\sum_x w(x),\qquad y_0=T_0^*w,\qquad y=T^*w,\\
g_0&=\log y_0,\qquad h=(y-y_0)/y_0,\qquad
\Delta=\log Z-H(y/Z).
\end{aligned}
$$

The adjoint $T^*$ sends free weights to output weights by convolution with $R$. Thus $y/Z$ is the output for a particular fixed choice of the free law. The number $\Delta$ measures the entropy deficit **before** that law has been reoptimized. We will bound how much reoptimization could gain.

Below $\|v\|_2^2=r^{-1}\sum |v|^2$. Constants with a subscript $m$ may depend on $m$ and are independent of $r$. The vector $y_0$ is bounded above and below by positive constants depending only on $m$. Moreover $T_0g_0=0$. For a nonzero residue this is the identity $\log A_m-h_m=0$. At the two full endpoints, symmetry makes either conditional expectation equal to their average, $\log A_n-h_n=0$. Telescoping the convolution gives $\|R-R_0\|_1\le\eta$, so $T-T_0$ has both its sup and $\ell^2$ operator norms bounded by $\eta$, and $\|h\|_\infty\le C_m\eta$.

### B.1.2. Making all row scores zero

We want to correct $\log y$ by a small output function whose row averages are precisely $d=T\log y$. At the fair comparison law we can construct a right inverse $B$ of $T_0$ explicitly.

- In the short case put $(Bc)(s)=c(s\bmod r)$. Adding the fair endpoint count leaves this residue unchanged.
- In the full case apply this rule away from residue zero. At $s=0,nr$ use $2^mc(0),2^mc(r)$ respectively and use zero at other multiples of $r$. The two extremes can only arise from their own free endpoints, each with conditional probability $2^{-m}$.

Both operator norms of $B$ are bounded in terms of $m$. For small $\eta$, $I+(T-T_0)B=TB$ has inverse given by the convergent geometric series in $-(T-T_0)B$. Consequently $E=B[I+(T-T_0)B]^{-1}$ has bounded norms and $TE=I$. Put $z=\exp(\log y-Ed)$. Then $T\log z=0$ exactly.

Since $\|d\|_\infty=O_m(\eta)$, expanding the exponential gives

$$
\frac{\sum z}{Z}\le1-\Delta+C_m\|d\|_2^2 .
\tag{B1}
$$

The linear term is exact. Indeed $\sum y Ed=\sum w TEd=\sum w d=\sum y\log y=Z\Delta$. The remaining terms are bounded by $C_m\|Ed\|_2^2$ after division by $Z$, since $Z/r$ is bounded above and below and $y$ is bounded. It remains to show that the row correction costs less than the deficit.

### B.1.3. What the deficit pays for

For $0\le j<r$ define $G_i(j)=\nu_i([0,j])$. Write $\mu_i=\mathbb E X_i/r$. We claim

$$
\sum_i\|G_i\|_2^2+\|h\|_2^2+\sum_i(\mu_i-1/2)^2+
\mathbf{1}_{\rm full}t/r\le C_m\Delta .
\tag{B2}
$$

The cumulative functions $G_i$ remember the length of a move as well as its probability. For instance moving mass $a$ from 0 to 1 changes just one entry, by $-a$, so its squared contribution is $a^2/r$.

Let $p=m^{-1}\sum_i\mu_i$. Let $y_p$ denote the output weights with the same $w$ and $m$ endpoint coins of common bias $p$. For $P=y/Z$ and $Q=y_p/Z$, write $C(P,Q)=-\sum_s P(s)\log Q(s)$. Split

$$
\Delta=[\log Z-H(Q)]+[H(Q)-C(P,Q)]+D(P\Vert Q).
$$

We examine these three terms in turn.

**The common bias.** The first bracket is at least $c_m(p-1/2)^2$ near $1/2$. In the full model the nonzero residue rows carry a uniformly positive total weight and have conditional law $\operatorname{Bin}(m,p)$. Row zero adds an independent fair coin and has entropy at most $h_n$. In the short model every row has the binomial law.

For clarity, differentiating the binomial entropy twice as in Appendix B of the paper gives at $1/2$ the value

$$
2m(m-1)\mathbb E\log(1+1/(B_{m-2}+1))-4m<0 .
$$

Here $B_j$ is a fair binomial count. The sign follows from $\log(1+x)<x$ and $\mathbb E[1/(B_{m-2}+1)]=2(1-2^{1-m})/(m-1)$.

**Unequal means and interior mass.** For a fixed ordinary sum $x$ use the average score

$$
C(x)=\sum_j(w(j)/Z)[-\log Q(x+j)] .
$$

At the coarse grid points $kr$ its second differences in $k$ are bounded below by a positive $c_m$. The nonzero columns give a uniformly positive multiple of the negative binomial log mass, whose curvature is independent of $p$. The remaining columns give negative logs of the convolution with a coin, hence convex sequences by log concavity.

In the short case $C$ is the linear interpolation of these values. In the full case, at each interior integer between consecutive grid points, the chord exceeds $C$ by at least $c_m/r$. We give the calculation because the scale $1/r$ is important.

Write $\lambda=A_n/A_m$, $b=(r-1+\lambda)^{-1}$, $B(k)=b_{m,p}(k)$ and

$$
u_k=-\log[\lambda b(B(k)+B(k-1))/2],\qquad
v_k=-\log[bB(k)].
$$

At $x=kr$ the score is $(\lambda b/2)(u_k+u_{k+1})+(r-1)b v_k$. At $x=kr+s$, $0<s<r$, exactly one free symbol lands at a multiple of $r$. Counting the others on either side gives the affine function

$$
(\lambda b/2+(r-s-1)b)v_k+
(\lambda b/2+(s-1)b)v_{k+1}+b u_{k+1}.
$$

Put $R_k=(\lambda/2)(1+[(1-p)/p]k/(n-k))$, so $u_k-v_k=-\log R_k$. Subtract the affine function extrapolated to $s=0$ from the actual left endpoint value. The result is

$$
\frac{\lambda b}{2}\left[\log(R_{k+1}/R_k)-2(1-1/\lambda)\log R_{k+1}\right],
\qquad 0\le k\le n-2.
\tag{B3}
$$

Reflection gives the right endpoint with $p$ replaced by $1-p$. At $p=1/2$ put $j=n-k-1$. The bracket becomes $\log(1+1/j)-2(1-1/\lambda)\log[\lambda n/(2j)]$.

We have $1\le\lambda\le2^{1/n}\le4/3$. To verify the upper bound, let $X$ be the first of the $n$ coins counted in $B_n$. Then

$$
h_n-h_{n-1}=I(X;B_n)=
\mathbb E D(\operatorname{Bern}(B_n/n)\Vert\operatorname{Bern}(1/2)).
$$

As a function of $z=2B_n/n-1$, the divergence is $[(1+z)\log(1+z)+(1-z)\log(1-z)]/2$. Its even power series has nonnegative coefficients summing to $\log 2$ and starts at degree two. Thus it is at most $(\log 2)z^2$. Now $\mathbb E z^2=1/n$.

For positivity of (B3), multiply the bracket by $j$. The first term is at least $\log 2$. The positive part of the subtracted term is at most $2\log 2$ times $\max_{x>0}x\log_+[(2/3)/x]=2/(3e)$. Here $\log_+(a)=\max(0,\log a)$. We used $1-1/\lambda\le\log\lambda$ and $x=j/n$. This leaves a strict margin. Continuity for the finite list of $k$ at each fixed $m$ proves the chord gap near $p=1/2$.

Apply the convex interpolant to replace each ordinary input by its same-mean endpoint coin and then average the coin parameters, as in Section 2.5. The second step gains at least $(c_m/2)\sum_i(\mu_i-p)^2$. Indeed subtract $c_m k^2/2$ from the coarse grid values before applying convexity. The increase of the expected square under averaging is exactly $\sum_i(\mu_i-p)^2$. In the full model the chord also contributes at least $c_m t(1-t)/r$ from outcomes with exactly one ordinary interior input. These gains lower-bound the second bracket.

**The output difference.** The last term $D(P\Vert Q)$ is at least $c_m\|y-y_p\|_2^2$ by strong convexity of $x\log x$ on the bounded range of the unnormalized weights and $Z/r\asymp_m1$. Since $\|y_p-y_0\|_2\le C_m|p-1/2|$, this controls $\|h\|_2^2$ as well. We have now bounded every term in (B2) except the cumulative functions.

### B.1.4. Why different ordinary perturbations cannot cancel

Expand the convolution in the signed measures $\nu_i$. In the short model the term linear in the $\nu_i$ at $kr+j$, $0\le j<r$, is

$$
A_m[b_{m-1}(k)-b_{m-1}(k-1)]\sum_i G_i(j).
$$

Indeed convolving a single $\nu_i$ with the short uniform weights gives $A_mG_i$ in the first block and $-A_mG_i$ in the next, because $\nu_i$ has total mass zero. The other fair coins translate these blocks. Higher-order terms have norm at most $C_m\eta\sum_i\|G_i\|_2$ by using this identity once and the total variation bound for each additional signed factor.

For the full model the free weights differ from the short ones at 0 and $r$ only. Thus we must add two translates of $R-R_0$ with bounded coefficients. This costs at most $C_m\eta/\sqrt r$ in the normalized norm. Its square is $O_m(\Delta)$ since

$$
\eta\le C_m\left(t+\sum_i|\mu_i-1/2|\right)
$$

and $t^2/r\le t/r$ for small $t$. The estimate on $\eta$ follows by comparing the upper endpoint mass with $\mu_i$, their difference being at most the interior probability.

Now each $G_i$ is nondecreasing on $0,\ldots,r-1$ and has grid mean $1/2-\mu_i$. Any two such functions have nonnegative covariance, by averaging the product of their differences at two independent grid points. Therefore

$$
\sum_i\|G_i\|_2^2\le
\operatorname{Var}_u\left(\sum_iG_i\right)+\sum_i(\mu_i-1/2)^2 .
$$

Here $u$ is uniform on the grid. Use the nonzero coefficient at $k=0$ of the linear term to bound $\|\sum G_i\|_2$ by $C_m(\sqrt\Delta+\eta\sum\|G_i\|_2)$. Squaring, applying Cauchy–Schwarz and absorbing the term with $\eta^2$ proves (B2) for sufficiently small $\eta$.

### B.1.5. The cost of optimizing the free input

Since $y=y_0(1+h)$, write the error in the row scores as

$$
d=Tg_0+T_0h+(T-T_0)h+T[\log(1+h)-h].
$$

The last two terms have norm $O_m(\eta\sqrt\Delta)$ by (B2), $\|h\|_\infty\le C_m\eta$ and the operator norm bounds. The first two terms have special cancellations.

**The baseline log score.** In the short model the linear terms of $Tg_0$ vanish in every row. Holding a single ordinary input fixed can change the block count from $B_{m-1}$ to $1+B_{m-1}$. The two expected scores agree by symmetry and their fair mixture has expectation zero. For a higher-order term, one signed factor acting on the blockwise constant score gives a finite sum of translates or reversals of $G_i$, multiplied by the bounded jumps of the score. All other signed factors are bounded in total variation. This gives norm $O_m(\eta\sum_i\|G_i\|_2)$.

In the full model, for free symbols $0<j<r$ there is an extra bounded correction whenever the output hits a multiple of $r$. The absolute correction is at most $C_m\Pr(R\bmod r=-j)$, writing $R$ also for the ordinary sum. Its sum over these $j$ is at most $C_m t$. The two free endpoints have errors $O_m(\eta)$ by comparison with $T_0g_0$.

**The relative change of output mass.** In the short model $T_0h=0$ because $y$ and $y_0$ both have mass $A_m$ in every residue. In the nonzero full rows

$$
(T_0h)(j)=(A_n-A_m)\Pr(R\bmod r=j)/A_m .
$$

Indeed the free residue weights are a constant $A_m$ plus extra mass $A_n-A_m$ at zero. Convolution moves this excess according to the ordinary residue law. The free endpoints again have errors $O_m(\eta)$.

The endpoint errors in the two terms and the correction vectors with sum norm $O_m(t)$ have squared normalized norm $O_m(\eta^2/r)$. In total,

$$
\|d\|_2^2\le C_m[\eta^2\Delta+\mathbf{1}_{\rm full}\eta^2/r]
\le C_m[\eta+\mathbf{1}_{\rm full}/r]\Delta .
$$

The second step uses $t^2\le\eta t$ and the mean bounds of (B2). By (B1), whenever $\Delta>0$ this proves strictness for sufficiently small $\eta$ in every short model and in all sufficiently large full models. If $\Delta=0$, (B2) forces every $G_i$ to vanish. Thus the ordinary inputs are fair endpoint coins. The unique free law then follows by conditioning on the residue.

### B.1.6. The finitely many smaller full alphabets

For each remaining $r$ it suffices to check the derivative at the candidate. Moving unit probability from either endpoint of one ordinary input to an interior symbol $y$ has entropy derivative

$$
-\frac{A_m}{4Z_{n,r}}\,
\mathbb E\log\frac{b_n(B_{n-2}+1)^2}
 {b_n(B_{n-2})b_n(B_{n-2}+2)}<0 .
$$

To see the factor $1/4$, condition on the free residue. All residues except $r-y$ have zero change in the expected baseline log score by the binomial reflection just used. At $r-y$ the shifted count is $1+B_{n-2}$. Compare it with $B_n$, obtained by adding two fair coins to $B_{n-2}$. The counts with offsets $0,1,2$ have relative weights $1,2,1$. Subtraction gives the displayed second difference. Its sign follows from strict log concavity of $b_n$.

All these derivative signs persist near the candidate because its output masses are positive. Any ordinary interior mass there can be moved back to an endpoint to improve entropy. On the endpoint face equality gives only the candidate by the calculation in F.1. Compactness also forces the free law towards the candidate along any competing sequence with $\eta\to0$, so this neighborhood suffices.

### B.1.7. Continuous inputs and arbitrary endpoint biases

For continuous inputs use the short argument with integrals over $[0,1)$ in place of the normalized grid sums. The cumulative functions are $G_i(x)=\nu_i([0,x])$. Convolution with interval length one still gives $G_i,-G_i$ on consecutive blocks, and $B$ replicates a function periodically. The identities hold almost everywhere. For small $\eta$ the ordinary sum has endpoint atoms, so a free input giving a sum with a density must itself have a density. All comparison weights are bounded above and away from zero. If the output entropy is $-\infty$, the bound holds immediately.

We finally justify starting near fair coins. Condition on the event that all ordinary inputs choose endpoints. Let $K$ be the number of high choices there, a sum of independent coins of biases $a_i$. By optimizing the free law within each residue, the best possible entropy conditional on this event is

| Model | Best conditional entropy |
|---|---|
| Short | $\log r+H(K)$ |
| Full | $\log[(r-1)e^{H(K)}+\exp(\max_b H(K+\operatorname{Bern}(b)))]$ |
| Continuous | $H(K)$ |

For the continuous formula the fractional part is the free input almost surely, with differential entropy at most zero. For the full formula, the zero residue offers one extra coin of freely chosen bias $b$.

If the bias vector stays away from $(1/2,\ldots,1/2)$, compactness and the strict fair-binomial maximum give a fixed gap in $H(K)$ below $h_m$. In the full formula the zero row contributes at most $e^{h_n}$ and the other rows retain a fixed fraction of the gap uniformly for $r\ge2$. The complementary event has probability at most $t$. Its conditional entropy is at most $\log(nr+1)$ in the discrete case and $\log n$ in the continuous case by the support length. Revealing which event occurred costs at most $H(\operatorname{Bern}(t))$ for $t\le1/2$. After cancellation of the common $\log r$, the possible gain is at most $H(\operatorname{Bern}(t))+O_m(t)$.

Hence every sequence reaching the candidate with $t\to0$ must have all $a_i\to1/2$, and therefore $\eta\to0$. This is precisely the case already proved. ∎

## B.2. Two ordinary users sharing an inward step

**Proposition B.2.** Suppose $n=3$ and the first two users take values in $\{0,d,r-d,r\}$, where $0<2d<r$ are integers. The last input is arbitrary on the full or short alphabet.

1. If each ordinary user assigns half its probability to each pair $\{0,d\}$ and $\{r-d,r\}$, the exact full and short optima are $\log Z_{3,r}$ and $\log r+h_2$ whenever $r\ge25d$ or $d$ divides $r$. The conditional probabilities within the two pairs are unrestricted.
2. For arbitrary four-point laws there is a finite absolute $K$ such that the same assertions hold whenever $r/d\ge K$. The proof does not evaluate $K$.
3. For real $0<d<1/2$ on the unit interval with ordinary supports $\{0,d,1-d,1\}$, the sharp differential entropy is $h_2$ under the fair-pair assumption for $d\le1/25$ or $d=1/j$, integer $j\ge3$. It is also sharp for arbitrary pair probabilities for all sufficiently small $d$.

Equality requires the candidate inputs, allowing permutations whenever permitted by the alphabet restrictions.

### B.2.1. What a one-step proof must control

For example, take $r=101,d=4$. An ordinary user may always choose 4 or 97. Its interior probability is one, so B.1 says nothing. Yet its deviation from the selected endpoint is at most four. In the sum of two such users the deviation is at most eight. Only free symbols close to a boundary between two blocks can then change the block count.

We first work out the case of one step on the integer grid. We will see that increasing the span past a fixed threshold merely inserts more identical, unaffected rows.

Start with $d=1$ and fair pair choices. The four parameters $a,b,c,e$ are conditional probabilities, as shown below.

| User | Conditional move given the low pair | Conditional move given the high pair |
|---|---|---|
| First | $0\to1$ with probability $a$ | $r\to r-1$ with probability $b$ |
| Second | $0\to1$ with probability $c$ | $r\to r-1$ with probability $e$ |

In particular the ordinary interior probabilities sum to $\lambda=(a+b+c+e)/2$. This use of $\lambda$ is local to B.2.

Ordinary totals have the form $kr+z$ for $k$ the number of high-pair choices, with $k\sim b_2$ and $z\in\{-2,-1,0,1,2\}$. Write $A=A_2=\sqrt8$ and $D_3=A_3=8/3^{3/4}$. A positive output weight $y$ proves $H(S)\le\log\sum y$ whenever every free row has $\mathbb E_R\log y(R+x)\ge0$.

Away from multiples of $r$, use $A b_2(k)$ on $kr+j$, $0<j<r$. These weights have base-two logs $-1/2,1/2,-1/2$. The numerical certificates vary weights within $L=4$ units of a multiple of $r$. A free row at distance greater than $L+2$ from both endpoints has expectation zero. For $r\ge2L+5=13$, the coefficients of all remaining rows agree with those at span 13. The variable-weight budget in the full case is $D_3+2LA$ and in the short case $(2L+1)A$. Every additional bulk residue adds $A$ to both the total budget and the actual weights.

### B.2.2. How a numerical box is checked

The [C++20 verifier](../verification/certify_endpoint_steps.cpp) checks closed four-dimensional boxes. We may exchange the two ordinary users and reflect both together with the free input. The short free alphabet is reflected about $(r-1)/2$, so its length is preserved. These operations allow the largest rate to be $a$. For each numerical leaf, every vertex row with positive mass in the adjustable region has a strictly positive log score, and the total adjusted mass is strictly below budget. Rows with no affected mass may have score zero. Row constraints are separately affine in each rate, hence all points of the box satisfy them. The log scores have units $2^{-40}$ bits. The mass units are $2^{-48}$, with rigorous upper bounds on exponentials obtained by rounded-up square roots and products. Strict rational lower bounds on $A,D_3$ are $2.82842712474618$, $3.50953070120663$. Every acceptance comparison uses integer arithmetic.

The only analytic leaf has $\lambda=(a+b+c+e)/2\le1/1024$. At $d=1$, the smaller spans are covered as described in the [run table](../verification/README.md), with full $r=3,4,5$ supplied by Proposition F.1.

### B.2.3. Why the small box around the candidate needs an analytic proof

At $a=b=c=e=0$ the candidate attains equality. No strict numerical separator can work throughout a closed box containing this point. The verifier stops here with an analytic obligation, $\lambda\le1/1024$. We provide explicit weights with strict savings whenever $\lambda>0$. If $\lambda=0$, both ordinary inputs are fair endpoint coins and the equality calculation is immediate.

**Full alphabet.** The first-order saving comes from a free residue that moves to zero. The cost of correcting the row constraints will be quadratic.

For the full case use $w,y_0,T,B$ from B.1 with $m=2$. Write $g_0=\log y_0$ and $v=Tg_0$. Coupling the kernel to its baseline changes it with probability at most $\lambda$. The oscillation of $g_0$ is less than $1.18$, giving $\|v\|_\infty\le1.18\lambda$, on at most six free-input rows within two steps of the ends. In unnormalized sums we have

$$
\sum wv\ge A(\log3)\lambda/4-18\lambda^2 .
\tag{B4}
$$

For a single unit of ordinary mass moved from either endpoint to an interior symbol $y$, the baseline term sums to zero. At the free residue $r-y$ the two resulting grid scores are both $(\log3)/4$, giving $A(\log3)/4$. The other nonzero residues instead have a $B_1$ or $1+B_1$ average of the bulk score, both zero. The free residue zero, split equally at the ends, gives zero as well. The two-input product of signed perturbations has mass norm at most $\lambda^2$, contributes on at most six rows, and $\|g_0\|_\infty<1$, $\max w<3$. This proves (B4).

Use output log weights $g_0-Bv$, adding $10\lambda^2$ to all output sites within six steps of a multiple of $r$.

Before adding this term the error is $-(T-T_0)Bv$, at most $9.44\lambda^2$ in sup norm. Nonzero errors occur within four input steps of an end, so every one of their outputs is protected. Other rows that meet the protected region also have strict slack for $\lambda>0$.

The linear mass change is $-\sum wv$. We have $\|Bv\|_\infty\le4.72\lambda$ and $\|Bv\|_1\le28.32\lambda$, using the unnormalized sum norm here. Taylor's remainder in the exponential is at most $96\lambda^2$, by $\max y_0\le A/2$. The original mass of the six-step region is at most $D_3+12A$, so protection costs at most $378\lambda^2$ after applying the first correction. The full budget is improved by at least $A(\log3)\lambda/4-500\lambda^2>0$ for $0<\lambda\le1/1024$.

**Short alphabet.** The linear gain disappears because all rows have the same length. We instead get a quadratic gain from the two outermost output sites and need the cost of correcting the row scores to be smaller than quadratic.

Use $w=A$, $y=T^*w$ and $v=T\log y$. The baseline takes values $A/4,A/2$. Since $y/A$ is a window probability for the ordinary sum, $h=(y-y_0)/y_0$ satisfies $\|h\|_\infty\le4\lambda$ and $T_0h=0$. The four contributions to $Tg_0$ in rows $0,1,r-2,r-1$, adding entries if rows coincide, are

$$
(\log2)/4\ (bc+ae-be,\quad be,\quad ac,\quad ae+bc-ac).
$$

For instance at row zero a high/high pair displaced inwards crosses to the central block, while a mixed pair with negative net displacement leaves it. The difference gives the first entry. Thus $\|Tg_0\|_\infty\le\lambda^2$ and $\sum Tg_0\ge0$. The contributions from $(T-T_0)h$ and $T[\log(1+h)-h]$ are at most $8\lambda^2$ and $9\lambda^2$. It follows that $\|v\|_\infty\le20\lambda^2$, $\|v\|_1\le200\lambda^2$, supported within four steps of the ends. We also have

$$
\sum y\log y\ge (A/64)\lambda^2 .
\tag{B5}
$$

Indeed $x\log x$ has second derivative at least $1/A$ on the range. The linear term of the expansion about $y_0$ is $A\sum Tg_0\ge0$. The masses at the two outermost sites decrease by $(A/4)(a+c-ac)$ and $(A/4)(b+e-be)$. Their squared decreases divided by $2A$ imply (B5), since $a+c-ac\ge(a+c)/2$ and similarly for $b+e-be$.

Here $F=TB-I$ is a zero-sum convolution on residues with norms at most $2\lambda$. Put $c'=-v+Fv$ and use log weights $\log y+Bc'$, adding $81\lambda^4$ within ten output steps of multiples of $r$. The identity $v+(I+F)(-v+Fv)=F^2v$ explains this choice. The residual before protection is $F^2v$, at most $80\lambda^4$ and supported within eight input steps of the ends. Thus every row meeting a modification has strict slack.

Uniform residue weights give $\sum y Bc'=A\sum c'=-\sum y\log y$. Also $\|c'\|_\infty\le21\lambda^2$, $\|c'\|_1\le210\lambda^2$. The exponential remainder is at most $6400\lambda^4$ using that the mass at every residue is $A$. The protected residues carry at most $21A$, and the added protection costs less than $5000\lambda^4$. The total mass is at most $rA-(A/64)\lambda^2+12000\lambda^4<rA$ for $0<\lambda\le1/1024$. At $\lambda=0$ the candidate itself gives equality. These estimates also apply if two protection intervals overlap, since their union is counted only once.

### B.2.4. Transferring the bound when the inward step is larger than one

**Steps dividing the span.**

For $r=jd$ use [Proposition F.4](finite-and-continuous.md) and the two unit-step results at span $j$. The short model gives $d$ identical short classes. The continuous grid identity of Proposition F.3 gives the result for $d=1/j$.

**Steps that do not divide the span.** An ordinary sum has the form $kr+zd$, with $|z|\le2$. Adding the free symbol $x$ gives $kr+(x+zd)$. Near the left endpoint of the free alphabet, write $x=\ell d+h$ with $0\le h<d$. The effect of any allowed displacement is to change $\ell$ by $z$ while leaving $h$ fixed. Near the right endpoint use $x-r$ in place of $x$. The same reasoning works there without assuming divisibility.

For general $r,d$ and fair pair choices, write a site near the boundary $kr$ as $kr+\ell d+h$, $0\le h<d$. On the line $h=0$ use a full boundary template for the full target. On every $h>0$ line use the short template because $\ell=0$ lies to the right of the grid boundary and the last permissible layer near $3r$ is $\ell=-1$. A short target uses short templates on every line. Retain the binomial weights elsewhere. Ordinary displacements are multiples of $d$, so the same $h$ is used along every path from a fixed last input when it encounters a boundary.

For width $L$, the left affected rows have $\lfloor x/d\rfloor\le L+2$ and the right affected rows have $\lfloor(x-r)/d\rfloor\ge-L-2$. When $r\ge(2L+5)d$ these windows are disjoint and give the respective coefficients from the unit-step template. For an unaffected output the reference layer is exactly the number of high choices. Per-line excess mass over the original candidate is the excess of the corresponding full or short template. Thus budgets add even if $d$ does not divide $r$. Use $L=4$ on numerical leaves. On analytic leaves use the formulas of B.2.3 on a span with separated boundary intervals, taking $L=6$ in the full case and $L=10$ in the short case. Each line may use its own width. The largest required separation is $(2\cdot10+5)d=25d$. This is the source of the constant 25 in the statement. The [path check](../verification/check_paper.py) includes steps that do not divide the span.

**Continuous version.** In the continuous model integrate over $h\in[0,d)$, where the full line has measure zero. Ordinary inputs have atoms, so any free input with an absolutely continuous sum has a density. Only the short templates contribute.

### B.2.5. Removing the assumption of equal pair probabilities

The key is to separate two decisions. The first selects the low or high pair. The second determines the inward move within the selected pair. Only the first decision needs to become nearly fair.

Suppose a sequence of noncandidate competitors reaches the candidate value with $r/d\to\infty$, or with $d\to0$ in the continuous case. Let $p,q$ be the two high-pair probabilities and $K'$ their count. Given $K'$, the final symbol and the inward displacement span at most $r+4d+1$ consecutive integer values, or an interval of length $1+4d$. The corresponding entropy bound forces $H(K')\to h_2$ and hence $p,q\to1/2$. Pass to a subsequence for the four inward rates. If their limiting $\lambda$ is zero, Proposition B.1 forces the candidate. Otherwise the four inward rates have a subsequence bounded away from the all-zero vector. We show that the strict margins of the fair templates persist.

Put $\bar p=(p+q)/2$. On unaffected bulk sites use $A b_{2,\bar p}(k)$, still of mass $A$ for a complete bulk column. The expected log of these reference weights under the true count of high choices is nonnegative, by the convex coin-averaging comparison of Lemma 5.1 and $H(\operatorname{Bin}(2,\bar p))\le h_2$. On a controlled site $s$ tilt the fair log weight by $\log[b_{2,\bar p}(k_s)/b_2(k_s)]$, where $k_s$ is its original block index clipped to $\{0,1,2\}$. Compare each path to the new bulk log at its true count of high choices $k$. Only controlled sites carry residuals. Those residuals differ from their fair counterparts by $O(|\bar p-1/2|)$, and the true probability of each path is its fair probability times $1+O(|p-1/2|+|q-1/2|)$. These comparisons are uniform for a fixed finite template. The common tilt leaves the mass of each unmodified complete column equal to $A$. Only a bounded number of entries in each template can affect its mass margin.

At every vertex of a certified box the fair residual sum is strictly positive whenever the controlled mass is positive, and zero is allowed when that mass vanishes. Thus for every row the residual is at least a positive constant times its controlled mass, by taking the minimum positive ratio over all vertices and rows. Multiaffinity passes this inequality throughout the box. Here the unmodified expected score for fair pair choices is zero, so residual and row score coincide. There are finitely many boxes and templates.

Analytic leaves with $\lambda$ bounded away from zero have the same property by the explicit protections above, counted only on the actual modified region. Their negative residual before protection occurs only on rows whose entire mass is protected. All of these templates have a strict mass margin. Both margins persist for $p,q$ sufficiently close to $1/2$, and the unaffected bulk columns still have the correct budget. Adding the per-line bounds contradicts the assumed sequence. This proves existence of $K$ and the equality characterization. ∎

## B.3. A sufficient condition on just one input law

B.1 asks for many inputs to be close to endpoint laws. Here it is enough to inspect the full probability table of one input. This comes at the price of a smaller, explicitly specified neighborhood. We consider only the full discrete model.

**Proposition B.3.** Fix $n\ge3$, $r\ge2$ and $1\le\lambda\le2^{1/n}$. Set $b=1/(r-1+\lambda)$ and $g(0)=g(r)=\lambda b/2$, $g(j)=b$ for $0<j<r$. If one input law $f$ satisfies

$$
\max_{0\le j\le r}|f(j)/g(j)-1|\le\epsilon,\qquad
\epsilon=\frac{b}{200n(n+1)},
\tag{B6}
$$

then $H(S)\le\log Z_{n,r}$ for all independent choices of the other inputs. Equality is possible only for the candidate configuration of the paper, up to permutation.

The center $\lambda=1$ splits the uniform zero residue equally. The choice $\lambda=A_n/A_{n-1}$ gives exactly the distinguished input (2), and lies in the indicated range by the information calculation following (B3). The other $n-1$ laws may differ from one another and may have full support.

### Comparing the other inputs at a fixed mean

Write $m=n-1$ and use $p$ for the average of their normalized means. First suppose $1/6\le p\le5/6$. Let $Q_f$ be the output law obtained by adding the input $f$ to $m$ independent endpoint coins of common bias $p$. Given an ordinary subtotal $x$, its expected negative log score is

$$
C_f(x)=\sum_{j=0}^r f(j)[-\log Q_f(x+j)] .
$$

We claim that linearly interpolating its values at $0,r,\ldots,mr$ gives a convex upper bound on $C_f$. At the grid points it is a nonnegative combination of negative logs of the binomial sequence $B(k)=b_{m,p}(k)$ and of $f(0)B(k)+f(r)B(k-1)$ and its shift, plus constants. The latter sequence normalizes to the convolution of a binomial with a coin. Log concavity proves convexity on the grid.

First take $f=g$. The chord comparison is exactly (B3). Below we prove that its bracket is at least $1/(10n)$ on the indicated range of $p$. Reflection treats the right endpoint. Thus the gap between each chord and the score at any interior integer is at least $b/(20n)$.

For a perturbed $f$, the ratio $Q_f/Q_g$ is a weighted average of values $f(j)/g(j)$. Hence the two negative log scores differ by at most $2\epsilon$. Also $Q_g/b$ lies between $6^{-m}/2$ and 2 throughout its support, so the oscillation of the reference score is less than $2n$. Since $\sum_j|f(j)-g(j)|\le\epsilon$, we obtain

$$
|C_f(x)-C_g(x)|\le 2(n+1)\epsilon .
$$

The chord gap loses at most twice this amount, strictly less than $b/(20n)$. The claimed convex upper bound follows.

Take expectations with respect to the ordinary sum. Replacing each ordinary input by an endpoint coin of the same mean and then equalizing the coin biases increases the expected convex upper bound, by Section 2.5 of the paper. At the resulting coarse grid points the upper bound equals the actual score. Thus

$$
H(S)\le\mathbb E[-\log Q_f(S)]\le H(Q_f)\le\log Z_{n,r}.
$$

The last inequality is the endpoint-face bound of F.1. If equality holds, the actual output equals $Q_f$ by the relative entropy identity and is the candidate output by F.1. Section 7.3 recovers the inputs.

### The scalar estimate in the chord comparison

Let $t=(1-p)/p\in[1/5,5]$, $j=n-k-1$ and $x=1+t(n-j)/j$. In (B3) we have $R_{k+1}=\lambda x/2$. Since $\lambda\le4/3$ and $2n(1-1/\lambda)\le2\log 2<7/5$, it suffices to show

$$
n\log(R_{k+1}/R_k)-\tfrac75\log_+(2x/3)\ge1/10 .
\tag{B7}
$$

Write $y=x-1$. By $\log z\ge1-1/z$, the first term is at least

$$
E=\frac{tn^2}{(j+1)[j+t(n-j)]}
=\frac{(t+y)^2}{t(1+y)(1+1/j)} .
$$

- If $x\le3/2$, the logarithmic penalty is zero and $E\ge\min(t,1)\ge1/5$ by the first expression.
- If $j\ge3$ and $3/2\le x\le6$, the inequality $(t+y)^2\ge4ty$ gives $E\ge3(1-1/x)$. Subtracting $(7/5)\log(2x/3)$ leaves a function whose minimum is at an endpoint, and both endpoint values exceed $1/2$.
- For $j\ge3$ and $x\ge6$, we have $y\ge5$, so $(t+y)^2/t$ is smallest at $t=5$. Thus $E\ge(3/20)(x+8+16/x)$. Bound $\log(2x/3)$ above by its tangent at 10 to get a difference of at least $x/100+12/(5x)-0.06>1/10$.
- For $j\le2$ and $n\ge32$, we have $E\ge n^2/[3(n+8)]\ge4n/15$. The penalty is at most $(7/5)\log(10n/3)$. The difference exceeds one at 32 and increases thereafter.

For the remaining finite range it is enough to test $t=1/5,5$. Indeed set $a=(k+1)/(n-k-1)$ and $c=k/(n-k)$, so $a>c$. The logarithm of $(1+at)/(1+ct)$ increases while the penalty vanishes. Where the penalty is active, the derivative of the left side divided by $n$ has the sign of $(1-h)a-c-hact$ with $h=7/(5n)$. It can change only from positive to negative.

The [rational check](../verification/check_examples.py) covers all 928 endpoints with $3\le n\le31$. It verifies the stronger comparison

$$
\left[\frac{1+at}{(1+ct)(1+1/(9n))}\right]^{5n}
\ge\max\left(1,\left[\tfrac23(1+at)\right]^7\right).
$$

Taking logs suffices because $n\log(1+1/(9n))\ge n/(9n+1)>1/10$. The [Chinese derivation](further-proofs-zh.md) also includes the complete short computation.

### Why extreme means cannot compete

Under $g$, the distinguished input on the normalized scale has variance

$$
\frac1{12}+\frac{1/r+\lambda-1}{6(r+\lambda-1)}\le\frac16.
$$

Under $f$ its mean square displacement from $1/2$ increases by at most $\epsilon/4$. The remaining inputs have total variance at most $mp(1-p)$. Adding independent uniform noise on $[-1/2,1/2]$ to the integer sum and applying the Gaussian entropy bound gives $H(S)\le\tfrac12\log[2\pi e(\operatorname{Var}S+1/12)]$. Therefore any system reaching $\log Z_{n,r}\ge\log r+h_m$ requires

$$
mp(1-p)\ge e^{2h_m}/(2\pi e)-3/16-\epsilon/4>5m/36 .
$$

Here $1/6+1/(12r^2)\le3/16$. For the last strict inequality use $e^{2h_2}=8$, $e^{2h_3}=64/3^{3/2}$, $2\pi e<17.1$ and $\epsilon/4<1/1000$. For $m\ge4$ the order-two entropy lower bound gives $e^{2h_m}\ge[4^m/\binom{2m}{m}]^2\ge3m+1$ by induction from $m=1$. Thus $1/6<p<5/6$ as required. ∎

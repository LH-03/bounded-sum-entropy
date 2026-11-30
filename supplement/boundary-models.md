# Rare interior symbols and a common inward step

Anonymous companion to *Maximum Shannon entropy for bounded integer sums with many summands*, version 1.1, 30 November 2026. Use $m=n-1$ and $A_j=e^{H(\operatorname{Bin}(j,1/2))}$ as in [the manuscript](../paper.md). A full last alphabet is $0,\ldots,r$ and a short one is $0,\ldots,r-1$. Its continuous counterpart is $[0,1]$. The conditional-variance proof of the manuscript's Theorem 1.1 is independent of this supplement.

## B.1. An alphabet-uniform local theorem

**Proposition B.1.** For each fixed $n\ge3$ there is $\epsilon_n>0$ with the following property. Designate one input as free. If the other $m$ inputs have total interior probability $\sum_{i=1}^{m}\Pr(0<X_i<r)\le\epsilon_n$, the output entropy is at most $\log Z_{n,r}$ in the full model and $\log r+h_m$ in the short model. In the continuous model the corresponding bound is $h_m$ for sums with a density. Equality requires fair ordinary endpoint choices and, respectively, the free law (2), a uniform short input or a uniform continuous input. The constant is independent of $r$.

*Proof.* Start with ordinary laws $P_i$ close to the fair endpoint law $e$ in total variation mass, writing $\nu_i=P_i-e$ and $\eta=\sum_i\|\nu_i\|_1$. The fair ordinary sum has law $R_0=e^{*m}$, the actual one has law $R=*P_i$. Let $Tg(x)=\int g(s+x)\,dR(s)$ and define $T_0$ similarly. Use unnormalized free weights $w(x)=A_m$ at the interior symbols and $w(0)=w(r)=A_n/2$ in the full case. In the short case use constant $A_m$. Put
$$
Z=\sum w,\quad y_0=T_0^*w,\quad y=T^*w,\quad
g_0=\log y_0,\quad h=(y-y_0)/y_0,\quad
\Delta=\log Z-H(y/Z).
$$
Here sums use counting measure, and below $\|v\|_2^2=r^{-1}\sum |v|^2$. The vector $y_0$ is bounded above and below by positive constants depending only on $m$, and $T_0g_0=0$ row by row because $A_d=e^{h_d}$. The operators $T-T_0$ have $\ell^2$ and sup norms at most $\eta$, and $\|h\|_\infty\le C_m\eta$.

A right inverse of $T_0$ in the short case is $(Bc)(s)=c(s\bmod r)$. In the full case use the same rule away from residue zero. At $s=0,nr$ set the values to $2^m c(0),2^m c(r)$, respectively, and at the other multiples of $r$ use zero. Both norms of $B$ are bounded in terms of $m$. The right inverse $E=B[I+(T-T_0)B]^{-1}$ exists by a Neumann series and obeys the same type of bounds for small $\eta$. Set $d=T\log y$ and $z=\exp(\log y-Ed)$. Then $T\log z=0$, $\|d\|_\infty=O_m(\eta)$, and
$$
\frac{\sum z}{Z}\le1-\Delta+C_m\|d\|_2^2 .
\tag{B1}
$$
Indeed $\sum y Ed=\sum w d=\sum y\log y=Z\Delta$, and Taylor's formula controls the quadratic remainder. Any free input has output entropy at most $\log\sum z$ by relative entropy.

The requisite lower bound for $\Delta$ is
$$
\sum_i\|G_i\|_2^2+\|h\|_2^2+\sum_i(\mu_i-1/2)^2+
\mathbf1_{\rm full}t/r\le C_m\Delta,
\tag{B2}
$$
where $G_i(j)=\nu_i([0,j])$ for $0\le j<r$, $\mu_i=\mathbb E X_i/r$ and $t=\sum_i\Pr(0<X_i<r)$. To prove it let $p=m^{-1}\sum\mu_i$ and $y_p$ be the output with the given $w$ and $m$ endpoint coins of common bias $p$. Split $\Delta$ into the entropy deficit at $y_p/Z$, the difference between the reference entropy and the actual cross-entropy against $y_p/Z$, and $D(y/Z\Vert y_p/Z)$. Each term has a sign, as follows.

The first is at least $c_m(p-1/2)^2$ for $p$ near $1/2$. In the full model nonzero residue rows have total weight bounded below and are $\operatorname{Bin}(m,p)$. The zero row adds an independent fair coin and its entropy is at most $h_n$. The short model has binomial rows throughout. The second derivative of $H(\operatorname{Bin}(m,p))$ at $1/2$ is $2m(m-1)\mathbb E\log(1+1/(B_{m-2}+1))-4m<0$, with $B_d$ fair binomial. Differentiate $mH(\operatorname{Bern}(p))-\mathbb E\log\binom{m}{B_{m,p}}$ twice and use $\log(1+x)<x$ and $\mathbb E[1/(B_{m-2}+1)]=2(1-2^{1-m})/(m-1)$.

For the second term form the expected score $C(x)=\sum_j(w(j)/Z)[-\log(y_p(x+j)/Z)]$ for a fixed ordinary total $x$. At multiples of $r$ its second differences have lower bound $c_m>0$. The nonzero columns supply a fixed positive fraction of $-\log b_{m,p}$, whose curvature is independent of $p$. The remaining columns are negative logs of the convolution of this binomial with a coin, hence convex. In the short case $C$ is the linear interpolant of its grid values. In the full case the chords exceed the scores at interior integers by at least $c_m/r$. Here are details of this last claim, which is needed uniformly in $r$. Write $\lambda=A_n/A_m$, $b=(r-1+\lambda)^{-1}$, and $R_k=(\lambda/2)(1+[(1-p)/p]k/(n-k))$. The difference between the grid score at the left endpoint $kr$ and the extrapolated line of the interior scores in that interval is
$$
\frac{\lambda b}{2}
\left[\log(R_{k+1}/R_k)-2(1-1/\lambda)\log R_{k+1}\right]\quad(0\le k\le n-2).
\tag{B3}
$$
To obtain it, use the two output scores $u_k=-\log[\lambda b(b_{m,p}(k)+b_{m,p}(k-1))/2]$ and $v_k=-\log[b\,b_{m,p}(k)]$. Their difference is $-\log R_k$. Counting the one wraparound residue gives $(\lambda b/2)[(u_k-v_k)-(u_{k+1}-v_{k+1})]+(\lambda-1)b(u_{k+1}-v_{k+1})$. Reflection gives the right endpoint. For positivity at $p=1/2$, put $j=n-k-1$. The bracket becomes $\log(1+1/j)-2(1-1/\lambda)\log[\lambda n/(2j)]$. We have $\lambda\le2^{1/n}\le4/3$. Indeed $h_n-h_{n-1}=\mathbb E D(\operatorname{Bern}(B_n/n)\Vert\operatorname{Bern}(1/2))\le(\log2)/n$, by the even power series in $2B_n/n-1$ with nonnegative coefficients summing to $\log2$. Multiply the bracket by $j$, use $j\log(1+1/j)\ge\log2$ and $x\log_+[(2/3)/x]\le2/(3e)$ for $x>0$. The bracket is strictly positive. Continuity on this finite list for fixed $m$ proves the $c_m/r$ bound near $p=1/2$.

Apply the convex interpolant first to replace each ordinary input by its same-mean endpoint coin, then to average its coin parameters. The averaging step gains at least $(c_m/2)\sum(\mu_i-p)^2$, by first subtracting $c_m k^2/2$ from the grid test. In the full model the chord gap also contributes at least $c_m t(1-t)/r$ on outcomes with exactly one interior input. The third term of the split is at least $c_m\|y-y_p\|_2^2$ by strong convexity of $x\log x$ on bounded intervals and $Z/r\asymp_m 1$. Since $\|y_p-y_0\|_2\le C_m|p-1/2|$, all terms of (B2) except the $G_i$ are now bounded.

Expand the convolution in the $\nu_i$. In a short-model output at $kr+j$, the linear part of $y-y_0$ is $A_m[b_{m-1}(k)-b_{m-1}(k-1)]\sum_i G_i(j)$. Convolving a single $\nu_i$ with the short uniform row gives $G_i,-G_i$ on adjacent blocks. Higher orders have norm at most $C_m\eta\sum\|G_i\|_2$ by convolving once this way and using total variation for each other factor. The full model adds two translates of $R-R_0$ with bounded coefficients, hence an extra $C_m\eta/\sqrt r$ in norm. Its square is $O_m(\Delta)$ since $\eta\le C_m[t+\sum|\mu_i-1/2|]$ and the other terms of (B2) have just been proved. Each $G_i$ is nondecreasing, of grid mean $1/2-\mu_i$. Nonnegative covariance of every pair implies $\sum\|G_i\|_2^2\le\operatorname{Var}_u(\sum G_i)+\sum(\mu_i-1/2)^2$. Use one nonzero binomial difference in the linear part and absorb the small higher-order term. This completes (B2).

Finally, in the short model the linear terms of $Tg_0$ vanish row by row. Moving one input across a block changes an expectation over $B_{m-1}$ to one over $1+B_{m-1}$, equal for the symmetric binomial score. A single signed factor acting on the step score is a finite combination of translated or reversed $G_i$ with bounded jump coefficients. Higher orders thus have norm at most $C_m\eta\sum\|G_i\|_2$. In the full model a nonendpoint row $j$ has extra score at multiples of $r$ bounded by $C_m\Pr(R\bmod r=-j)$, with total over $j\ne0$ at most $C_m t$. The two endpoint rows have error $O_m(\eta)$. Also $T_0 h=0$ in the short model because every residue has mass $A_m$ in both outputs. In nonzero full rows $(T_0 h)(j)=(A_n-A_m)\Pr(R\bmod r=j)/A_m$, again with endpoint errors $O_m(\eta)$. Expand $d=Tg_0+T_0h+(T-T_0)h+T[\log(1+h)-h]$. The resulting estimate is
$$
\|d\|_2^2\le C_m[\eta^2\Delta+\mathbf1_{\rm full}\eta^2/r]
 \le C_m[\eta+\mathbf1_{\rm full}/r]\Delta .
$$
The last step uses $t^2\le\eta t$ for the interior part and (B2) for bias terms. Equation (B1) proves strictness for $\Delta>0$, small $\eta$ and large full $r$, and for every short $r$. If $\Delta=0$, (B2) and the $G_i$ force fair ordinary endpoints. The unique free law follows by conditioning on the residue. For the finitely many smaller full $r$ use local strictness at the candidate. In detail, transferring unit mass from an ordinary endpoint to an interior symbol there has entropy derivative
$$
-\frac{A_m}{4Z_{n,r}}\,
\mathbb E\log\frac{b_n(B_{n-2}+1)^2}
 {b_n(B_{n-2})b_n(B_{n-2}+2)}<0 .
$$
Condition on the free residue and use $B_n=B_{n-2}+$ two fair coins to get this formula. The finitely many signs persist locally, and the endpoint face has the unique optimum (2). Compactness forces the free law towards (2) along any competing sequence of fair-limit ordinary laws.

For continuous inputs replace the short sums and normalized grid norms by integrals, $r$ by unit length, and the finite-grid $G_i$ by the CDF perturbations on $[0,1)$. The short uniform convolution still gives $G_i,-G_i$, and $B$ is periodic replication of an interval function. Equalities of rows hold almost everywhere. When $\eta$ is small the ordinary sum has endpoint atoms, so a free law giving an absolutely continuous sum must itself have a density. The proof applies to every such free law.

It remains to allow arbitrary endpoint biases when $t$ is small. Conditional on all ordinary inputs choosing endpoints, their upper-endpoint coins have biases $a_i$. Let $K$ be their sum. The best free-input entropy in that event equals $\log r+H(K)$ in the short case and $\log[(r-1)e^{H(K)}+e^{\max_b H(K+\operatorname{Bern}(b))}]$ in the full case. In the continuous case the optimum is $H(K)$ by conditioning on the fractional part. If the $a_i$ stay away from all fair, the strict fair-binomial maximum and compactness give a fixed positive gap in $H(K)$, and the full formula retains a fixed fraction of this gap uniformly for $r\ge2$. The complementary event has probability at most $t$, and the elementary mixing-entropy bound costs at most $H(\operatorname{Bern}(t))+O_m(t)$ beyond the preceding bound, with the common $\log r$ canceled. The continuous conditioning is legitimate for small $t$ because the ordinary sum then has atoms. Therefore any competing sequence with $t\to0$ must have $\eta\to0$, where the conclusion was proved. ∎

## B.2. Two ordinary users sharing an inward step

**Proposition B.2.** Suppose $n=3$ and the first two users take values in $\{0,d,r-d,r\}$, where $0<2d<r$ are integers. The last input is arbitrary on the full or short alphabet.

1. If each ordinary user assigns half its probability to each pair $\{0,d\}$ and $\{r-d,r\}$, the exact full and short optima are $\log Z_{3,r}$ and $\log r+h_2$ whenever $r\ge25d$ or $d$ divides $r$. The conditional probabilities within the two pairs are unrestricted.
2. For arbitrary four-point laws there is a finite absolute $K$ such that the same assertions hold whenever $r/d\ge K$. The proof does not evaluate $K$.
3. For real $0<d<1/2$ on the unit interval with ordinary supports $\{0,d,1-d,1\}$, the sharp differential entropy is $h_2$ under the fair-pair assumption for $d\le1/25$ or $d=1/j$, integer $j\ge3$. It is also sharp for arbitrary pair probabilities for all sufficiently small $d$.

Equality requires the candidate inputs, allowing permutations whenever permitted by the alphabet restrictions.

### A finite system of inequalities

Start with $d=1$ and fair pair choices. Use $a,b,c,e$ for the four conditional probabilities of moving inwards, ordered low then high for each user. Ordinary totals have the form $kr+z$ for $k$ the number of high-pair choices, with $k\sim b_2$ and $z\in\{-2,-1,0,1,2\}$. Write $A=A_2=\sqrt8$ and $D_3=A_3=8/3^{3/4}$. A positive output weight $y$ proves $H(S)\le\log\sum y$ whenever every free row has $\mathbb E_R\log y(R+x)\ge0$.

Away from multiples of $r$, use $A b_2(k)$ on $kr+j$, $0<j<r$. These weights have base-two logs $-1/2,1/2,-1/2$. The numerical certificates vary weights within $L=4$ units of a multiple of $r$. A free row at distance greater than $L+2$ from both endpoints has expectation zero. For $r\ge2L+5=13$, the coefficients of all remaining rows agree with those at span 13. The variable-weight budget in the full case is $D_3+2LA$ and in the short case $(2L+1)A$. Every additional bulk residue adds $A$ to both the total budget and the actual weights.

The [C++20 verifier](../verification/certify_endpoint_steps.cpp) checks closed four-dimensional boxes. By common reflection and exchange of users the largest rate may be taken to be $a$. For each numerical leaf, every vertex row with positive mass in the adjustable region has a strictly positive log score, and the total adjusted mass is strictly below budget. Rows with no affected mass may have score zero. Row constraints are separately affine in each rate, hence all points of the box satisfy them. The log scores have units $2^{-40}$ bits. The mass units are $2^{-48}$, with rigorous upper bounds on exponentials obtained by rounded-up square roots and products. Strict rational lower bounds on $A,D_3$ are $2.82842712474618$, $3.50953070120663$. Every acceptance comparison is integer arithmetic. The only analytic leaf has $\lambda=(a+b+c+e)/2\le1/1024$. At $d=1$, the smaller spans are covered as described in the [run table](../verification/README.md), with full $r=3,4,5$ supplied by Proposition F.1.

### Estimates for the analytic leaf

For the full case use $w,y_0,T,B$ from B.1 with $m=2$. Write $g_0=\log y_0$ and $v=Tg_0$. Coupling the kernel to its baseline changes it with probability at most $\lambda$. The oscillation of $g_0$ is less than $1.18$, giving $\|v\|_\infty\le1.18\lambda$, on at most six free-input rows within two steps of the ends. In unnormalized sums,
$$
\sum wv\ge A(\log3)\lambda/4-18\lambda^2 .
\tag{B4}
$$
For a single unit of ordinary mass moved from either endpoint to an interior symbol $y$, the baseline term sums to zero. At the free residue $r-y$ the two resulting grid scores are both $(\log3)/4$, giving $A(\log3)/4$. The other nonzero residues instead have a $B_1$ or $1+B_1$ average of the bulk score, both zero. The free residue zero, split equally at the ends, gives zero as well. The two-input product of signed perturbations has mass norm at most $\lambda^2$, contributes on at most six rows, and $\|g_0\|_\infty<1$, $\max w<3$. This proves (B4).

Use output log weights $g_0-Bv$, adding $10\lambda^2$ to all output sites within six steps of a multiple of $r$. Before adding this term the error is $-(T-T_0)Bv$, at most $9.44\lambda^2$ in sup norm. Nonzero errors occur within four input steps of an end, so every one of their outputs is protected. Other rows that meet the protected region also have strict slack for $\lambda>0$. The linear mass change is $-\sum wv$. We have $\|Bv\|_\infty\le4.72\lambda$ and $\|Bv\|_1\le28.32\lambda$, using the unnormalized sum norm here. Taylor's remainder in the exponential is at most $96\lambda^2$, by $\max y_0\le A/2$. The original mass of the six-step region is at most $D_3+12A$, so protection costs at most $378\lambda^2$ after applying the first correction. The full budget is improved by at least $A(\log3)\lambda/4-500\lambda^2>0$ for $0<\lambda\le1/1024$.

For the short case use $w=A$, $y=T^*w$ and $v=T\log y$. The baseline takes values $A/4,A/2$. Since $y/A$ is a window probability for the ordinary sum, $h=(y-y_0)/y_0$ satisfies $\|h\|_\infty\le4\lambda$ and $T_0h=0$. The four contributions to $Tg_0$ in rows $0,1,r-2,r-1$, adding entries if rows coincide, are
$$
(\log2)/4\ (bc+ae-be,\quad be,\quad ac,\quad ae+bc-ac).
$$
For instance at row zero a high/high pair displaced inwards crosses to the central block, while a mixed pair with negative net displacement leaves it. The difference gives the first entry. Thus $\|Tg_0\|_\infty\le\lambda^2$ and $\sum Tg_0\ge0$. The contributions from $(T-T_0)h$ and $T[\log(1+h)-h]$ are at most $8\lambda^2$ and $9\lambda^2$. It follows that $\|v\|_\infty\le20\lambda^2$, $\|v\|_1\le200\lambda^2$, supported within four steps of the ends. Also
$$
\sum y\log y\ge (A/64)\lambda^2 .
\tag{B5}
$$
Indeed $x\log x$ has second derivative at least $1/A$ on the range. The linear term of the expansion about $y_0$ is $A\sum Tg_0\ge0$. The masses at the two outermost sites decrease by $(A/4)(a+c-ac)$ and $(A/4)(b+e-be)$. Their squared decreases divided by $2A$ imply (B5), since $a+c-ac\ge(a+c)/2$ and similarly for $b+e-be$.

Here $F=TB-I$ is a zero-sum convolution on residues with norms at most $2\lambda$. Put $c'=-v+Fv$ and use log weights $\log y+Bc'$, adding $81\lambda^4$ within ten output steps of multiples of $r$. The residual before protection is $F^2v$, at most $80\lambda^4$ and supported within eight input steps of the ends. Thus every row meeting a modification has strict slack. Uniform residue weights give $\sum y Bc'=A\sum c'=-\sum y\log y$. Also $\|c'\|_\infty\le21\lambda^2$, $\|c'\|_1\le210\lambda^2$. The exponential remainder is at most $6400\lambda^4$ using that the mass at every residue is $A$. The protected residues carry at most $21A$, and the added protection costs less than $5000\lambda^4$. The total mass is at most $rA-(A/64)\lambda^2+12000\lambda^4<rA$ for $0<\lambda\le1/1024$. At $\lambda=0$ the candidate itself gives equality. These estimates also apply if two protection intervals overlap, since their union is counted only once.

### Transfer to arbitrary steps and pair probabilities

For $r=jd$ use Proposition F.4 and the two unit-step results at span $j$. The short model gives $d$ identical short classes. The continuous grid identity of Proposition F.3 gives the result for $d=1/j$.

For general $r,d$ and fair pair choices, write a site near the boundary $kr$ as $kr+\ell d+h$, $0\le h<d$. On the line $h=0$ use a full boundary template for the full target. On every $h>0$ line use the short template because $\ell=0$ lies to the right of the grid boundary and the last permissible layer near $3r$ is $\ell=-1$. A short target uses short templates on every line. Retain the binomial weights elsewhere. Ordinary displacements are multiples of $d$, so the same $h$ is used along every path from a fixed last input when it encounters a boundary. For width $L$, the left affected rows have $\lfloor x/d\rfloor\le L+2$ and the right affected rows have $\lfloor(x-r)/d\rfloor\ge-L-2$. When $r\ge(2L+5)d$ these windows are disjoint and give the respective coefficients from the unit-step template. For an unaffected output the reference layer is exactly its macro high-pair count. Per-line excess mass over the original candidate is the excess of the corresponding full or short template. Thus budgets add even if $d$ does not divide $r$. Use $L=4$ on numerical leaves and at most $L=10$ on analytic leaves. Each line may use its own width. In the continuous model integrate over $h\in[0,d)$, where the full line has measure zero. Ordinary inputs have atoms, so any free input with an absolutely continuous sum has a density. Only the short templates contribute.

To remove fair pair probabilities, suppose a sequence of noncandidate competitors reaches the candidate value with $r/d\to\infty$, or with $d\to0$ in the continuous case. Let $p,q$ be the two high-pair probabilities and $K'$ their count. Given $K'$, the final symbol and the microdisplacement span at most $r+4d+1$ consecutive integer values, or an interval of length $1+4d$. The corresponding entropy bound forces $H(K')\to h_2$ and hence $p,q\to1/2$. Pass to a subsequence for the four inward rates. If their limiting $\lambda$ is zero, Proposition B.1 forces the candidate. Otherwise the fair templates remain valid for small macro biases, as we show next.

Put $\bar p=(p+q)/2$. On unaffected bulk sites use $A b_{2,\bar p}(k)$, still of mass $A$ for a complete bulk column. The expected log of these reference weights under the true macro count is nonnegative, by the convex coin-averaging comparison of Lemma 5.1 and $H(\operatorname{Bin}(2,\bar p))\le h_2$. On a controlled site $s$ tilt the fair log weight by $\log[b_{2,\bar p}(k_s)/b_2(k_s)]$, where $k_s$ is its original block index clipped to $\{0,1,2\}$. Compare each path to the new bulk log at its true macro count $k$. Only controlled sites carry residuals. Those residuals differ from their fair counterparts by $O(|\bar p-1/2|)$, and the true probability of each path is its fair probability times $1+O(|p-1/2|+|q-1/2|)$. These comparisons are uniform for a fixed finite template.

At every vertex of a certified box the fair residual sum is strictly positive whenever the controlled mass is positive, and zero is allowed when that mass vanishes. Thus for every row the residual is at least a positive constant times its controlled mass, by taking the minimum positive ratio over all vertices and rows. Multiaffinity passes this inequality throughout the box. Here the complete fair macro bulk expectation is zero, so residual and row score coincide. There are finitely many boxes and templates. Analytic leaves with $\lambda$ bounded away from zero have the same property by the explicit protections above, counted only on the actual modified region. Their negative residual before protection occurs only on rows whose entire mass is protected. All of these templates have a strict mass margin. Both margins persist for $p,q$ sufficiently close to $1/2$, and the unaffected bulk columns still have the correct budget. Adding the per-line bounds contradicts the assumed sequence. This proves existence of $K$ and the equality characterization. ∎

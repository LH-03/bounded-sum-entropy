# Maximum Shannon entropy for bounded integer sums with many summands

Anonymous manuscript for review · Version 1.1 · 30 November 2026

## Abstract

Let $M_{n,r}$ be the largest Shannon entropy of the sum of $n$ independent random variables taking values in $\{0,\ldots,r\}$. Write $h_j$ for the entropy of a fair binomial random variable with $j$ trials. Kovačević conjectured that $M_{n,r}=\log(e^{h_n}+(r-1)e^{h_{n-1}})$. We prove the conjecture, including uniqueness up to permutation, whenever $n\ge C r^8$ for an absolute constant $C$. For arbitrary growth of the alphabet, we prove that the difference between the maximum and the conjectured value is $O(n^{-41/40})$, uniformly in $r$. A quantitative stability statement identifies a single summand which accounts for almost all displacement from the endpoints. The proof compares conditional variances before and after reflection, using the residue of the sum modulo $r$. We also determine the minimum collision probability for all $n,r$, without a symmetry assumption. The three results have analytic proofs and accompanying Lean 4 formal proofs.

**Keywords.** Shannon entropy, discrete convolution, extremal distributions, bounded independent summands, collision probability.

## 1. The extremal problem

Each of $n$ users selects an integer independently, and the receiver observes only their ordinary sum. The input laws can differ. Write $S=\sum_{i=1}^n X_i$, where $0\le X_i\le r$, and let $M_{n,r}$ denote the maximum of $H(S)$ over the product of the $n$ probability simplexes. Throughout, $n,r\ge2$, $\log$ is the natural logarithm, and $0\log 0=0$. Put
$$
b_d(k)=2^{-d}\binom{d}{k},\qquad h_d=H(b_d),\qquad
A_d=e^{h_d},\qquad Z_{n,r}=A_n+(r-1)A_{n-1}.
\tag{1}
$$
We set $b_d(k)=0$ outside $0\le k\le d$. The proposed extremizer has $n-1$ independent fair choices between $0$ and $r$. The remaining input has law
$$
f_{n,r}(0)=f_{n,r}(r)=\frac{A_n}{2Z_{n,r}},\qquad
f_{n,r}(j)=\frac{A_{n-1}}{Z_{n,r}}\quad(0<j<r).
\tag{2}
$$
Kovačević [1] gave this construction, proved that it yields $\log Z_{n,r}$, and established optimality in several cases, including $n=2$ for every $r$. His subsequent ternary theorem [2] settles $r=2$ for every $n$. For the binary alphabet the corresponding extremum is the fair binomial entropy [3]. In the continuous model, Ordentlich [5] and Yu [6] studied the role of symmetry and of interval concentration. The discrete problem retains the atoms at integer boundaries when the inputs are divided by $r$. The expansion of fair binomial entropy used below is a classical special case of the binomial entropy asymptotics studied by Jacquet and Szpankowski [7].

<a name="theorem-1-1"></a>

**Theorem 1.1 (eventual exactness).** There is an absolute constant $C$ such that, for every $r\ge2$ and every $n\ge C r^8$,
$$
M_{n,r}=\log Z_{n,r}.
$$
The maximizing inputs are exactly (2) and $n-1$ fair endpoint inputs, up to permutation. We do not track a numerical value for $C$ in this manuscript.

<a name="theorem-1-2"></a>

**Theorem 1.2 (uniform approximation and stability).** There is an absolute constant $C$ such that
$$
0\le M_{n,r}-\log Z_{n,r}\le Cn^{-41/40}
\tag{3}
$$
for all $n,r\ge2$. Equivalently, uniformly in the alphabet,
$$
M_{n,r}=\log r+\tfrac12\log(\pi e n/2)-\frac{1-1/r}{2n}+O(n^{-41/40}).
$$
Let $U_i=X_i/r$, let $e$ put half its mass at each of $0,1$, and let $f^*_{n,r}$ be (2) rescaled to $[0,1]$. If $H(S)\ge\log Z_{n,r}$, some index $*$ satisfies
$$
\begin{aligned}
\sum_{i\ne *}\mathbb E\min(U_i,1-U_i)&\le Cn^{-1/80},\\
W_1(\mathcal L(U_*),f^*_{n,r})&\le Cn^{-1/80},\\
\sum_{i\ne *} W_1(\mathcal L(U_i),e)^2&\le Cn^{-1/40}.
\end{aligned}
\tag{4}
$$
Here $W_1(P,Q)$ is the infimum of $\mathbb E|X-Y|$ over couplings of $P,Q$.

<a name="theorem-1-3"></a>

**Theorem 1.3 (minimum collision probability).** If $S'$ is an independent copy of $S$, then for all $n,r\ge2$,
$$
\min\Pr(S=S')=
\frac{\binom{2n-2}{n-1}}{4^{n-1}}\,
\frac{2n-1}{r(2n-1)+1}.
\tag{5}
$$
Up to permutation, $n-1$ inputs are fair endpoint inputs. The remaining law assigns $n/[r(2n-1)+1]$ to each endpoint and $(2n-1)/[r(2n-1)+1]$ to each interior point. These weights generally differ from (2).

For example, when $n=r=3$, the minimum in (5) is $15/128$. Two inputs are fair on $\{0,3\}$ and the third has weights $(3,5,5,3)/16$. The Shannon conjecture is still unresolved by our general results for unrestricted $n=3,r=6$. Theorem 1.1 fixes any alphabet and eventually gives equality. Theorem 1.2 allows the alphabet to grow arbitrarily fast, in which case it gives an error bound.

The proofs of Theorems 1.1, 1.2 and 1.3 end in Sections 5, 6 and 7, respectively. Section 2 gives the entropy and rounding estimates used below.

## 2. Residues, conditional variance, and rounding

Write $T=S/r$, $J=S\bmod r$, $Y=J/r=\{T\}$, and $K=\lfloor T\rfloor$. Identify residues with points of the grid $\{0,1/r,\ldots,(r-1)/r\}$ on the circle as needed. Conditional sums omit zero-probability rows. Write $w$ for their law, $u$ for the uniform grid law, $\delta=\|w-u\|_{\rm TV}=\frac12\sum_j|w_j-1/r|$, and $d_j=n-\mathbf1_{j\ne0}$. For the inputs (2), the conditional law of $K$ given $J=j$ is $b_{d_j}$. Maximizing $H(w)+\sum_j w_j h_{d_j}$ over $w$ gives $\log Z_{n,r}$ and uniquely gives $w_j=A_{d_j}/Z_{n,r}$. This proves achievability in Theorems 1.1 and 1.2.

For $g(x)=x(1-x)$ on $[0,1]$, write
$$
A=\sum_i\mathbb E g(U_i),\quad B=\sum_i(\mathbb E U_i-1/2)^2,\quad
V=\operatorname{Var}(\mathbb E[T\mid J]),\quad
L=A+B+V=\frac n4-\mathbb E\operatorname{Var}(T\mid J).
\tag{6}
$$
Set $c_r=(1-1/r)/4$ and $G_n=\tfrac12\log(\pi e n/2)$. Throughout the proof constants in $O(\cdot)$ and in inequalities denoted by $C$ are absolute unless otherwise specified.

**Lemma 2.1 (entropy budget).** If $H(S)\ge\log Z_{n,r}$, then
$$
nD(w\Vert u)+2L\le 2c_r+C/n.
\tag{7}
$$

*Proof.* Conditionally on $J=j$, compare $K$ by relative entropy with the law on $\mathbb Z$ proportional to $\exp[-(k-\mathbb E[K\mid j])^2/(2v)]$, with $v=n/4$. Poisson summation for the Gaussian bounds its normalizing sum by $\sqrt{2\pi v}(1+2\sum_{\ell\ge1}e^{-2\pi^2 v\ell^2})$, uniformly in the center. Averaging gives
$$
H(S)\le\log r-D(w\Vert u)+G_n-2L/n+O(e^{-c n}).
\tag{8}
$$
The fair binomial entropy equals $G_d+O(d^{-2})$. For a direct derivation use (19) with $k$ a fair binomial of variance $d/4$ and fourth centered moment $3d^2/16-d/8$. The three terms of order $1/d$ cancel. This special calculation uses no localization assumption. Substitution in (1) gives $\log Z_{n,r}=\log r+G_n-2c_r/n+O(n^{-2})$ with an absolute error constant, because only the fraction $(r-1)/r$ carries the $n-1$ term. Comparison with (8) proves (7). In particular, $A+B+V=O(1)$ and $\delta=O(n^{-1/2})$ by Pinsker's inequality. ∎

**Lemma 2.2 (symmetric rounding).** Let $U_i$ be independent, symmetric about $1/2$, and supported in $[0,1]$. If $\Pr(T\in\mathbb Z)=0$ and $\psi$ on $\{0,\ldots,n-1\}$ is symmetric about $(n-1)/2$ and increases towards the center, then
$$
\mathbb E\psi(\lfloor T\rfloor)\ge\sum_k b_{n-1}(k)\psi(k).
\tag{9}
$$
In the grid model allow integer atoms and put $V_0=K-d_J/2$. Then
$$
D_{\rm orb}:=\mathbb E[d_J/4-V_0^2]\ge0.
\tag{10}
$$

*Proof.* Condition on the radii in $2U_i-1=a_i\varepsilon_i$, with $0\le a_i\le1$ and independent fair signs. Two sign vectors $x,y$ in the strict upper tail $\sum a_i\varepsilon_i>n-2j$ satisfy $n-2j<\sum_i a_i(x_i+y_i)/2\le n-d_H(x,y)$, where $d_H$ denotes Hamming distance. For $1\le j\le\lfloor n/2\rfloor$, Kleitman's diameter theorem [4] bounds this family's size by $2\sum_{k=0}^{j-1}\binom{n-1}{k}$. Dividing by $2^n$ bounds each upper tail of $\lfloor T\rfloor$ by that of $b_{n-1}$. Symmetry gives the lower tails and hence (9).

For (10), condition again on the radii. If all inputs take endpoints, $K$ is fair binomial and the conditional deficit is zero. Otherwise choose an input whose two values are strictly interior and add an independent, symmetric continuous noise small enough to preserve the bounds and every noninteger bin. At a pre-existing integer $k$, the two neighboring bins become equally likely. Their average value of $(K-(n-1)/2)^2-(n-1)/4$ is $(k-n/2)^2-n/4+1/2$. Elsewhere the score is unchanged. Applying (9) to the negative quadratic shows that the unsmoothed expected score is at most zero, conditionally on every choice of radii. Averaging proves (10). ∎

**Lemma 2.3 (loss upon addition modulo one).** Put $W=A-\mathbb E g(Y)$. For a subset $I$, put $s_I=\sum_{i\in I}\mathbb E g(U_i)$. Then $W\ge0$ and for any partition $I,I^c$,
$$
W\ge 2(s_I-W)_+(s_{I^c}-W)_+.
\tag{11}
$$
If $A\ge1/10$ and $W$ is sufficiently small, some $*$ satisfies $s_{\{*\}^c}\le C W$.

*Proof.* For $x,y\in[0,1]$,
$$
g(x)+g(y)-g(\{x+y\})=2\min(xy,(1-x)(1-y))\ge 2g(x)g(y).
$$
Apply the identity within each group and then between groups. The groups are independent, and each within-group loss is between $0$ and $W$. This proves (11). If every summand contributes at most $A/2$, accumulate summands until their total first exceeds or reaches $A/4$. Both sides of this partition have size at least $A/4$, contradicting (11) for small $W$. Apply (11) once more to the index contributing more than $A/2$ and its complement. ∎

## 3. Reflection on a finite residue grid

Replace each input law by the average of itself and its reflection about $1/2$, preserving independence. Mark the resulting quantities by tildes. Reflection preserves $A$. A centered characteristic function is replaced by its real part, so every characteristic-function modulus decreases. We use the resulting comparison for a variance coefficient.

**Lemma 3.1 (finite-grid reflection estimate).** For inputs satisfying (7),
$$
L\ge\widetilde L-Cr^3\delta.
\tag{12}
$$

*Proof.* Set $t_i=\Pr(0<U_i<1)$ and $a_i=\Pr(U_i=1\mid U_i\in\{0,1\})$, with any choice when the conditioning event is empty. On the interior grid $g\ge1/(2r)$, and $|a_i-\mathbb E U_i|\le t_i$. Thus $\sum_i t_i+\sum_i(a_i-1/2)^2=O(r)$. With $\phi(z)=\mathbb E e^{izT}$ define, for complex $z$ near zero,
$$
F(z)=\sum_{k=0}^{r-1}
\frac{\phi(2\pi k+z)\phi(-2\pi k-z)}{\cos^{2n}(z/2)},\qquad
D_0(z)=F(z)-\widetilde F(z).
$$
These are even analytic functions by periodicity and the change $k\mapsto-k\bmod r$. On the real axis $D_0\ge0$. Also $0\le D_0(0)\le4r\delta^2$, since every nonconstant Fourier coefficient of $w$ has modulus at most $2\delta$ and the zero-frequency terms cancel.

For input $i$, consider the factor
$\phi_i(2\pi k+z)\phi_i(-2\pi k-z)/\cos^2(z/2)$, where $\phi_i$ is the characteristic function of $U_i$. Replace $U_i$ by an endpoint coin of bias $a_i$. This changes the law in total variation by at most $t_i$, so the derivative of the difference of these factors is $O(t_i)$ on $|z|\le1/2$, uniformly in $k$. Indeed, the exponential and its first derivative in $z$ are uniformly bounded there, and the denominator stays away from zero. The factor for the coin is $1+(2a_i-1)^2\tan^2(z/2)$, and the original factor has modulus at most one at zero. Its modulus on the disk is therefore at most $1+C t_i|z|+C(a_i-1/2)^2|z|^2$. This also applies to the reflected laws. At radius $R=1/[4(1+r)]$ the products are bounded absolutely and $|D_0(z)|\le Cr$. Write $D_0(z)=D_0(0)+d_2 z^2+O(r|z/R|^4)$ for $|z|\le R/2$ by Cauchy's estimate. Nonnegativity at $z=R\sqrt{\delta}/2$ gives $d_2\ge-Cr^3\delta$. For $\delta=0$ use the minimum at zero directly.

Fourier orthogonality identifies the quadratic coefficient of $F$ as
$$
r\sum_j w_j^2\bigl(n/4-\operatorname{Var}(T\mid J=j)\bigr).
$$
In fact, for an independent copy $(T',J')$, the unnormalized frequency sum is $r\sum_j w_j^2\mathbb E[e^{iz(T-T')}\mid J=J'=j]$. To compare the coefficient with $L$, condition on all individual residues. Only the endpoint coins remain random. Subtracting $\sum a_i$ from the conditional mean leaves a term bounded in absolute value by $M$, the number of nonzero individual residues. By total variance,
$$
\sum_j w_j|n/4-\operatorname{Var}(T\mid J=j)|
\le \sum_i(a_i-1/2)^2+\mathbb E[M/4+M^2]=O(r^2).
$$
Here $M$ is a sum of independent indicators of total mean $O(r)$. The error upon replacing the factor $rw_j$ by $1$ is at most $Cr^3\delta$. For the reflected law, Fourier inversion gives $|\widetilde w_j-1/r|\le 2\delta$ and its interior masses are unchanged. The same error bound applies. Subtracting the two coefficients proves (12). ∎

**Lemma 3.2 (one summand carries the interior mass).** For $n\ge C_0 r^8$ with a sufficiently large absolute $C_0$, every input with $H(S)\ge\log Z_{n,r}$ has an index $*$ such that
$$
\tau:=\sum_{i\ne *}t_i\le 1/4,\qquad \delta\le C r^3/n.
\tag{13}
$$

*Proof.* Define $h_r(0)=0$, $h_r(y)=y-1/2$ on the nonzero grid. In the reflected model $V_0=\widetilde T-n/2-h_r(\{\widetilde T\})$, with $V_0$ as in (10). Total variance and (10) give
$$
\widetilde L=\frac{1-\widetilde w_0}{4}+\Gamma,\qquad
\Gamma=D_{\rm orb}+\mathbb E\bigl[\mathbb E(V_0\mid\widetilde J)^2\bigr]\ge0.
\tag{14}
$$
Use (7), (12), $|\widetilde w_0-1/r|\le2\delta$, and $D(w\Vert u)\ge2\delta^2$. The resulting quadratic inequality gives $\delta\le C r^3/n$ and $\Gamma\le C r^6/n$.

Since $g+h_r^2=\mathbf1_{\{y\ne0\}}/4$ on the grid, expansion of $\mathbb E(\widetilde T-n/2)^2=n/4-A$ yields
$$
A-\mathbb E_{\widetilde w}g=D_{\rm orb}-2\mathbb E[V_0 h_r(\{\widetilde T\})]\le \Gamma+\sqrt{\Gamma}.
$$
The function $g$ on the circle has absolutely summable Fourier coefficients, as its nonzero coefficients are $O(k^{-2})$ by integration by parts. The nonconstant grid frequencies of both residue laws have modulus at most $2\delta$ and their grid-constant frequencies coincide. Consequently $|\mathbb E_wg-\mathbb E_{\widetilde w}g|\le C\delta$. Also $\mathbb E_u g=(1-r^{-2})/6\ge1/8$. We obtain $A\ge\mathbb E_wg\ge1/10$ and $W\le Cr^3/\sqrt n$ once $C_0$ is large. Lemma 2.3 gives $\sum_{i\ne *}\mathbb E g(U_i)\le CW$. Each nonzero interior mass costs at least $1/(2r)$ per unit. It follows that $\tau\le C r^4/\sqrt n$, which gives (13) by increasing $C_0$. ∎

## 4. A uniform residue and the endpoint biases

Fix the distinguished input from Lemma 3.2. Let $\rho$ be its residue law, let $a$ be its conditional probability of the upper endpoint at residue zero, and let $\pi$ be the residue law of the other inputs together. Their conditional upper-endpoint probabilities are again $a_i$. For a probability vector $p$, $\|p\|_2^2$ here means $\sum_j p_j^2$.

**Lemma 4.1 (one exactly uniform residue).** Replace $\rho$ by $u$ while preserving $a$ and all ordinary inputs. If $L'$ denotes (6) in the modified model, then
$$
L'\ge c_r+\sum_{i\ne *} e_i+
\frac{1-\|\pi\|_2^2}{4r}+\frac{\|\pi\|_2^2}{r}(a-1/2)^2,\qquad
e_i=\frac1r\sum_{k=0}^{r-1}\bigl(\Pr(X_i\le k)-1/2\bigr)^2.
\tag{15}
$$

*Proof.* Given the uniform total residue $J=j$, all ordinary inputs retain their independent laws. Set $x=\sum_{i\ne *} U_i-j/r$. The conditional quotient has law $\lceil x\rceil+B_a\mathbf1_{\{x\in\mathbb Z\}}$, where $B_a$ is an independent Bernoulli variable of parameter $a$. Conditional on $B_a$, the rounding function is either $\lceil x\rceil$ or $\lfloor x\rfloor+1$. Use the independent-coordinate variance inequality $\operatorname{Var}F\le\frac12\sum_i\mathbb E(F-F^{(i)})^2$, where the superscript replaces coordinate $i$ by an independent copy. For either rounding rule and fixed ordinary inputs and replacement, exactly $|X_i-X_i'|$ of the $r$ choices of $j$ give a jump of magnitude one. The averaged contribution equals $\mathbb E|X_i-X_i'|/(2r)=1/4-e_i$, by summing the indicators of crossing each of the $r$ cuts. The variance of the conditional mean as $B_a$ changes is $a(1-a)\pi_j^2$ at $j$. Summing over uniform $j$ gives (15). ∎

**Lemma 4.2 (improved estimates).** Under the hypotheses of Lemma 3.2,
$$
\delta+\|\rho-u\|_{\rm TV}=O(n^{-1}),\qquad
\tau=O(r/n),\qquad
\sum_{i\ne *}(a_i-1/2)^2+(a-1/2)^2=O(r/n).
\tag{16}
$$

*Proof.* Write $\pi=(1-s)\delta_0+s\nu$, with $s\le\tau$. Since $w-u=(\rho-u)*\pi$, the triangle inequality gives
$\epsilon:=\|\rho-u\|_{\rm TV}\le\delta/(1-2s)\le2\delta$. Thus $\rho_j,w_j\in[1/(2r),2/r]$ by (13) for sufficiently large $C_0$.

We claim $|L-L'|\le C\epsilon$ with an absolute constant. Only one bounded input changes, so its contribution to the unconditional variance changes by $O(\epsilon)$. Given all individual residues, subtract $a+\sum_{i\ne *}a_i$ from the conditional mean of $T$. The remaining variable $R_0$ is bounded by $1+M$ in absolute value, with $M$ the number of ordinary interior inputs. Conditional on $J=j$, the likelihood ratio of the ordinary residues to their unconditioned law is at most $\max_\ell\rho_\ell/w_j\le4$. Thus $z_j=\mathbb E[R_0\mathbf1_{J=j}]$ satisfies $|z_j|\le Cw_j$, since $\mathbb EM\le1/4$. The same holds in the modified model. Couple only the distinguished residues with mismatch probability $\epsilon$, independently of the ordinary variables. Then $\sum_j|z_j-z'_j|+\sum_j|w_j-w'_j|\le C\epsilon$ by the bound $1+M$. The conditional-mean variance is $\sum z_j^2/w_j-(\sum z_j)^2$. The two partial derivatives of $z^2/w$ are bounded on the convex region $|z|\le Cw$, $w>0$. This proves the claim.

Now (7), (15) and Pinsker's inequality imply $n\delta^2\le C\delta+C/n$, whence $\delta+\epsilon=O(1/n)$. Keeping the positive terms in (15) gives $\sum e_i=O(1/n)$ and $1-\|\pi\|_2^2=O(r/n)$. We have $\pi_0\ge1-\tau$ and $1-\pi_0\ge\tau(1-\tau)$, the latter by the event that exactly one ordinary input is interior. Hence $1-\|\pi\|_2^2\ge2\pi_0(1-\pi_0)\ge2\tau(1-\tau)^2$. The last term of (15) controls $(a-1/2)^2$. For the ordinary biases use $\Pr(X_i=0)=(1-t_i)(1-a_i)$ and retain the $k=0$ terms of $\sum e_i$. Since $\sum t_i^2\le\tau^2$, this gives (16). ∎

## 5. Removing the last interior probabilities

For this section $n\ge C_0r^8$. Use the same reference distribution for the original inputs and for a comparison model in which every ordinary input is an endpoint coin of bias $a_i$. The distinguished input keeps its actual law. Write $N=n-1$, $m_0=\sum_{i\ne *}a_i$, $\beta_0=(m_0+a)/n$, and $\beta_j=m_0/N$ for $j>0$. With $b_{d,\beta}$ denoting the $\operatorname{Bin}(d,\beta)$ mass function, take
$$
Q(kr+j)=\rho_j b_{d_j,\beta_j}(k).
\tag{17}
$$
Under (16) this distribution is positive on the entire output alphabet.

**Lemma 5.1 (the comparison model).** The expectation of $-\log Q$ in the endpoint comparison model is at most $\log Z_{n,r}$.

*Proof.* Given $j$, the quotient is a sum of $d_j$ independent coins of mean total $d_j\beta_j$. The function $k\mapsto-\log b_{d_j,\beta_j}(k)$ is convex on its integer support. For any convex test, averaging two coin parameters while keeping their sum fixed increases its expectation because the coefficient of their product is an expected nonnegative second difference. Iterating pairwise averaging and passing to the limit shows that the cross-entropy is at most $H(\operatorname{Bin}(d_j,\beta_j))\le h_{d_j}$, where the last inequality is the fair-binomial maximum [3]. Average in $j$ and use $H(\rho)+\sum_j\rho_jh_{d_j}\le\log Z_{n,r}$. ∎

**Lemma 5.2 (a binomial score near its center).** Fix at most three ordinary inputs to deterministic interior symbols in the endpoint comparison model. Given the distinguished residue $\ell$, denote the resulting quotient by $D$, its residue by $j$, and put $d=d_j$, $\beta=\beta_j$. Uniformly in all the choices, including fixing no input,
$$
\mathbb E[-\log b_{d,\beta}(D)]
=G_n+\frac2n\left[\operatorname{Var}D-\frac n4+
                     (\mathbb ED-d\beta)^2\right]
 +O\big((1+r)^2/n^2\big).
\tag{18}
$$
For the unshifted fair binomial with $d=n$ the error is $O(n^{-2})$ with no alphabet parameter.

*Proof.* The quotient is a sum of independent coins plus a deterministic integer of size at most three. It lies in $\{0,\ldots,d\}$. By (16) and Cauchy–Schwarz,
$$
|\mathbb ED-d/2|\le C(1+\sqrt r),\qquad
\operatorname{Var}D=d/4+O(1),\qquad |\beta-1/2|\le C\sqrt r/n.
$$
The first two estimates follow by omitting at most three coins and allowing the distinguished endpoint coin only when $\ell=0$. For $x=k-d/2$, Stirling's formula with its remainder and Taylor expansion on $|x|\le d/4$ give
$$
-\log b_d(k)=\tfrac12\log(\pi d/2)+2x^2/d+
 \frac{4x^4}{3d^3}-\frac{2x^2}{d^2}+\frac1{4d}
 +O\!\left(d^{-2}+\frac{x^2}{d^3}+\frac{x^4}{d^4}
                         +\frac{|x|^6}{d^5}\right).
\tag{19}
$$
For example the quartic term comes from $d[(1/2+t)\log(1+2t)+(1/2-t)\log(1-2t)]$ at $t=x/d$, the negative quadratic correction from $\frac12\log(1-4t^2)$, and $1/(4d)$ from the first Stirling corrections.

Set $X=D-d/2$. The third centered moment is $O(n)$ and the fourth is $3(\operatorname{Var}D)^2+O(n)$ by independence and bounded summands. Thus $\mathbb EX^2=d/4+O(1+r)$ and $\mathbb EX^4=3d^2/16+O(n(1+r)+r^2)$. Also $\mathbb E|X|^6=O(n^3+r^3)$, obtained by integrating the usual Hoeffding tail for a sum of bounded independent variables and adding its mean shift. The event $|X|>d/4$ has exponentially small probability and $-\log b_d(k)\le d\log2$. In expectation the three explicit corrections after $2x^2/d$ cancel to first order, since $1/4-1/2+1/4=0$. The error is $O((1+r)^2/n^2)$. In particular the same calculation for fair coins gives $h_n=G_n+O(n^{-2})$.

To introduce the bias subtract $D\log(2\beta)+(d-D)\log(2(1-\beta))$ from the fair score. With $\theta=\beta-1/2$ its expected change is $-4\theta\,\mathbb EX+2d\theta^2+O(|\mathbb EX||\theta|^3+d\theta^4)$. This completes the square. Finally $d\in\{n-1,n\}$, so
$\tfrac12\log(\pi d/2)+2\operatorname{Var}D/d
=G_n+2(\operatorname{Var}D-n/4)/n+O(n^{-2})$,
using $\operatorname{Var}D=d/4+O(1)$. Replacing $d$ by $n$ in the squared-mean term is within the error. ∎

*Proof of Theorem 1.1.* Fix one ordinary input $i$ to $y\in\{1,\ldots,r-1\}$ in the comparison model. Given distinguished residue $\ell$, the new residue is $j=(\ell+y)\bmod r$ and the quotient gains a carry $c_\ell=\mathbf1_{\{\ell+y\ge r\}}$ but loses coin $i$. Relative to the reference mean of the new row its mean shift is
$$
c_\ell-a_i+a(\mathbf1_{\{\ell=0\}}-\mathbf1_{\{j=0\}}).
$$
The comparison quotient in the original row has exactly its reference mean. Its variance drops by $a_i(1-a_i)$ after the replacement. For fair $a_i,a$ and uniform $\ell$, the displayed shift is zero at $\ell=0,r-y$ and has square $1/4$ at the other $r-2$ residues. The change in the leading conditional score of (18), averaged over $\ell$, is therefore
$$
\frac2n\left[-\frac14+\frac{r-2}{4r}\right]=-\frac1{rn}.
\tag{20}
$$
By (16) all biases in this formula differ from $1/2$ by $O(\sqrt{r/n})$, and $\|\rho-u\|_{\rm TV}=O(n^{-1})$. The resulting change in (20) is $O(\sqrt{r/n}/n+1/n^2)$. The change in the residue score $-\log\rho_j$ is $D(\rho\Vert\operatorname{shift}_y\rho)$, with the sign of the shift chosen accordingly. By the chi-square upper bound and $\min_j\rho_j\ge1/(2r)$ it is $O(r/n^2)$. Together with (18) this makes the total change at most $-1/(2rn)$ whenever the absolute constant in $n\ge C r^8$ is sufficiently large.

For two or three fixed replacements the variance change and the mean shift from the new row's reference mean are both $O(1)$. The residue score is again a translated comparison with $\rho$. Equation (18) bounds the total increase by $O(1/n)$. For four or more replacements the bound $-\log Q\le Cn$ suffices, since all $\beta_j$ stay in $[1/4,3/4]$ and $r\le n$.

The true inputs admit an exact mixture over the ordinary users choosing interior symbols. Conditional on that set and the actual interior symbols, all remaining ordinary inputs are precisely their comparison coins. The probability of exactly one replacement is at least $\tau(1-\tau)$. The probabilities of at least two and at least four replacements are at most $\tau^2/2$ and $\tau^4/24$, respectively, by independence. Hence the increase in expected score relative to Lemma 5.1 is at most
$$
-\frac{\tau(1-\tau)}{2rn}+O(\tau^2/n+n\tau^4).
$$
By (16), when $\tau>0$ the error divided by $\tau/(rn)$ is $O((r^2+r^4)/n)$. Making $C$ larger forces a strictly negative change. Relative entropy gives $H(S)\le\mathbb E[-\log Q(S)]$, so $H(S)\ge\log Z_{n,r}$ forces $\tau=0$.

It remains to identify equality when all ordinary inputs are endpoint coins. In that case the conditional quotient is a sum of $d_j$ coins, so its entropy is at most $h_{d_j}$. By strict equality in the fair-binomial maximum, or by applying its equality case to any positive nonzero residue row and then to the zero row, all ordinary coins and the distinguished endpoint coin are fair. Equality in the residue optimization forces $\rho_j=A_{d_j}/Z_{n,r}$, with every entry positive. This gives (2) and proves Theorem 1.1. Alternatively, equality in Lemma 5.1 and in relative entropy gives the fair-binomial output in every row, and the root argument in Section 7 recovers all inputs. ∎

## 6. The first correction on arbitrary alphabets

For the uniform bound we keep only low frequencies. This avoids requiring $r$ to be small compared with $n$. Use the notation of (6) and set
$$
v_r=\mathbb E_u h_r^2=\frac{(r-1)(r-2)}{12r^2},\qquad
e_r=\mathbb E_u g=\frac{1-r^{-2}}6=c_r-v_r.
$$

**Lemma 6.1 (reflection at low frequencies).** Suppose $H(S)\ge\log Z_{n,r}$. Put $m=\lfloor n^{3/20}\rfloor$. If $\mathcal K$ consists of at most $2m$ distinct nonzero classes modulo $r$, represented by integers of absolute value at most $2m$, then
$$
\left(\sum_{k\in\mathcal K}
|\mathbb E[(\widetilde T-n/2)e^{2\pi i k\widetilde T}]|^2\right)^{1/2}
\le\sqrt V+O(n^{-1/40}).
\tag{21}
$$

*Proof.* For one $k$ put $f_i=\mathbb E e^{2\pi ikU_i}$, $a_i'=\mathbb E[(U_i-\mathbb E U_i)e^{2\pi ikU_i}]$, and
$b'_k=\mathbb E[(T-\mathbb E T)e^{2\pi ikT}]=\sum_i a_i'\prod_{j\ne i} f_j$.
By subtracting $1$ from the exponential and using $\min(x,1-x)\le2g(x)$, we obtain $\sum_i|a'_i|+\sum_i|\widetilde a'_i|\le C|k|A\le C|k|$. For integer $k$, $\widetilde f_i=\Re f_i$ and $\widetilde a'_i=i\Im\mathbb E[(U_i-1/2)e^{2\pi ikU_i}]$. In particular $|\widetilde a'_i|\le |a'_i|+|f_i|/2$.

Let $F=\prod_i|f_i|$. If some $|f_i|\le\sqrt F$, isolate that term in each sum for $b'_k$ and $\widetilde b'_k$. Every product omitting any different index contains this small factor. The isolated reflected term is at most the modulus of the isolated original term plus $F/2$. If all $|f_i|>\sqrt F$, every product omitting one factor has modulus at most $\sqrt F$. If $F=0$, two zero factors annihilate both sums, and for a single zero the isolated comparison holds directly. We obtain
$$
|\widetilde b'_k|\le |b'_k|+C(1+|k|)\sqrt F .
\tag{22}
$$
For $r\nmid k$, $F\le2\delta\le C/\sqrt n$ by (7), also bounding the modulus of the reflected residue coefficient. The exponentials in $\mathcal K$ have Gram matrix on $L^2(w)$ with unit diagonal and off-diagonal modulus at most $2\delta$. Its operator norm is at most $1+C m/\sqrt n$. The inner products of these exponentials with $\mathbb E[T-\mathbb ET\mid Y]$ give the coefficients $b'_k$ up to conjugation. Their squared sum is at most $(1+C m/\sqrt n)V$. Now (22) costs $O(m^{3/2}n^{-1/4})=O(n^{-1/40})$ in the vector norm. ∎

**Lemma 6.2 (a uniform lower bound on the variance deficit).** Under the same hypothesis,
$$
A+2\sqrt{Vv_r}\ge c_r+v_r-Cn^{-1/40}.
\tag{23}
$$

*Proof.* We may take $n$ sufficiently large. First suppose $r\le2m$. Apply (10) to $\widetilde T$ and expand $V_0=\widetilde T-n/2-h_r(\{\widetilde T\})$. It gives
$$
A+2\mathbb E[(\widetilde T-n/2)h_r(\{\widetilde T\})]
\ge(1-\widetilde w_0)/4+\mathbb E_{\widetilde w}h_r^2.
$$
Fourier inversion bounds $|\widetilde w_j-1/r|\le C/\sqrt n$, so the right side is at least $c_r+v_r-O(r/\sqrt n)$. The discrete Fourier coefficients of $h_r$ have zero mean and squared norm $v_r$ under the normalization $r^{-1}\sum_j$. Pair its Fourier expansion with (21), taking representatives of absolute value at most $r/2$. This proves (23) in this case.

Suppose $r>2m$. Write $h(y)=\{y\}-1/2$, and smooth it by an independent variable $Z$ with an even smooth density supported on $(-\eta,\eta)$, obtained by scaling a fixed compactly supported density, with $\eta=m^{-1/2}$. Set $h_\eta(y)=\mathbb E h(y+Z)$ and $X=\widetilde T-n/2$. The mean of $h_\eta$ on the circle is zero, its $L^2$ norm is at most $1/\sqrt{12}$, and its Fourier coefficients satisfy $|\widehat h_\eta(k)|\le C|k|^{-1}(1+\eta|k|)^{-4}$ for $k\ne0$ by four integrations by parts in the smoothing density. The frequencies $0<|k|\le m$ are distinct modulo $r$. For higher frequencies the bound $|\widetilde b'_k|\le C|k|$ from the preceding proof holds without a restriction modulo $r$. Consequently
$$
2\mathbb E[Xh_\eta(\widetilde T)]\le
2\sqrt{V/12}+O(n^{-1/40}+\eta^{-4}m^{-3})
=2\sqrt{V/12}+O(n^{-1/40}).
\tag{24}
$$

Condition on all radii in the reflected model. Let $b_i\in[0,1/2]$ be the smaller of the two possible values, and write $A_O=\sum b_i(1-b_i)$. If at least one $b_i\ge\eta$, add $Z$ to that input. It stays symmetric and supported in $[0,1]$, and the sum avoids integers almost surely. Equation (9) applied to the negative quadratic gives a second moment at most $(n-1)/4$ about $(n-1)/2$ for the rounded sum. Use $\lfloor\widetilde T+Z\rfloor-(n-1)/2=X+Z-h(\widetilde T+Z)$ and $\mathbb E[X^2\mid O]=n/4-A_O$. Since $|\mathbb E[2Zh(\widetilde T+Z)\mid O]|\le\eta$, this yields
$$
A_O+2\mathbb E[Xh_\eta(\widetilde T)\mid O]\ge
1/4+\mathbb E[h(\widetilde T+Z)^2\mid O]-\eta .
$$
On the remaining radius configurations the left side is nonnegative. Conditional on the other signs and on $Z$, the contribution of sign $i$ to twice the cross expectation is $(1/2-b_i)[h(y-b_i)-h(y+b_i)]$ for a translate $y$. The bracket is at least $-2b_i$. Adding the $i$th term of $A_O$ gives at least $b_i^2$.

The probability of the remaining configurations is $O(\eta^{1/3}+r^{-1}+n^{-1/2})$. To see this, their residue is $\sum_i\pm b_i\bmod1$, with independent fair signs, and on these configurations $\sum b_i^2\le\eta\sum b_i$. Since $\mathbb E\sum b_i\le2A$, Chebyshev's inequality bounds their probability by $\Pr(\operatorname{dist}(\widetilde T,\mathbb Z)\le t)+C\eta/t^2$ for $t=\eta^{1/3}$. For $t<1/4$, the event indicator is bounded by twice the periodic triangle $(1-\operatorname{dist}(y,\mathbb Z)/(2t))_+$. The triangle is a normalized autocorrelation of an interval indicator, so its Fourier coefficients are nonnegative and sum to one. Its uniform grid expectation is $O(t+1/r)$, and replacing the uniform law by the reflected law costs $O(n^{-1/2})$ by the nonconstant frequency bounds. This proves the probability estimate.

The circle average of $h^2$ is $1/12$ and its nonzero Fourier coefficients are $O(k^{-2})$. Hence $\mathbb E h(\widetilde T+Z)^2=1/12+O(n^{-1/2}+r^{-2})$, where multiples of $r$ contribute $O(r^{-2})$. Average the conditional inequality, discarding at most $1/2$ times the exceptional probability. By (24) and $\eta^{1/3}=O(n^{-1/40})$, $A+2\sqrt{V/12}\ge1/3-O(n^{-1/40})$. In this range $c_r=1/4+O(1/r)$ and $\sqrt{v_r}=1/\sqrt{12}+O(1/r)$, proving (23). ∎

*Proof of Theorem 1.2.* Combining (7) and (23) gives
$$
B+(\sqrt V-\sqrt{v_r})^2\le Cn^{-1/40},\qquad
L\ge c_r-Cn^{-1/40}.
$$
Equation (8) and the expansion of $\log Z_{n,r}$ now imply (3). They also imply $D(w\Vert u)=O(n^{-41/40})$. From the two bounds above and (23) we have $|V-v_r|+|A-e_r|=O(n^{-1/80})$. Since $\mathbb E_wg=e_r+O(n^{-1/2})$, Lemma 2.3 gives an index $*$ for which $\sum_{i\ne *}\mathbb E g(U_i)=O(n^{-1/80})$. This proves the first bound in (4).

In the circle metric, the expected distance from the distinguished residue to the total residue is at most $\sum_{i\ne *}\mathbb E\min(U_i,1-U_i)$. The total residue law is within $O(n^{-1/2})$ of $u$ in total variation. Lift $u$ to an interval law by splitting its mass at zero equally between $0$ and $1$. This lift has mean $1/2$. For any interval 1-Lipschitz test function $f$, the function $f(x)-[f(1)-f(0)]x$ defines a circle 2-Lipschitz test. By the dual formula for $W_1$, the interval distance is therefore bounded by twice the circle distance plus the absolute difference of means. The distinguished mean is within $\sqrt B$ of $1/2$. The uniform lift and (2) differ in total variation by $O(1/n)$, since $e^{h_n-h_{n-1}}=1+O(1/n)$ by Lemma 2.1's binomial expansion. These facts give the second bound. Finally, round each ordinary $x$ to $1$ with probability $x$ and to $0$ otherwise. The cost to its same-mean endpoint law is $2\mathbb E g(U_i)$, and the cost from there to $e$ is $|\mathbb E U_i-1/2|$. Squaring and summing uses $B=O(n^{-1/40})$ and $(\sum_{i\ne *}\mathbb E g(U_i))^2=O(n^{-1/40})$. For the bounded values of $n$ omitted in the proof, the trivial support bound and the nonnegative entropy budget allow an absolute enlargement of $C$. ∎

## 7. Collision probability

Here the same rounding lemma yields an exact answer for every alphabet and number of summands. Write $p$ for the output law, $\ell_d=\sum_k b_d(k)^2$ and $g_d(k)=b_d(k)/\ell_d$. Let $Z^{(2)}=\ell_n^{-1}+(r-1)\ell_{n-1}^{-1}$.

*Proof of Theorem 1.3.* For $\phi_i(t)=\mathbb E e^{it(X_i-r/2)}$, Parseval gives
$$
\Pr(S=S')=\sum_s p(s)^2=\frac1{2\pi}\int_{-\pi}^{\pi}\prod_i|\phi_i(t)|^2\,dt.
$$
Independent reflection averaging replaces each $\phi_i$ by its real part. Thus the collision probability can only decrease. If any input is asymmetric, its imaginary part is a nonzero trigonometric sum, nonzero on an open subinterval arbitrarily close to zero. All other moduli are positive near zero, so the decrease is strict.

Consider symmetric inputs and condition on their radii as in Lemma 2.2. If only endpoints occur, $\mathbb E g_{d_J}(K)=\sum_k b_n(k)g_n(k)=1$. Otherwise smooth a strictly interior input as in the proof of (10). At a pre-existing integer $k$, its old score $g_n(k)$ is at least the average of the new scores $g_{n-1}(k-1),g_{n-1}(k)$. Indeed, $b_n(k)$ is their two underlying masses averaged, and $\ell_n\le\ell_{n-1}$ by convexity of the square. All other scores agree. The smoothed score has expectation at least one by (9). Consequently $\mathbb E_p g_{d_J}(K)\ge1$.

Define $q(kr+j)=g_{d_j}(k)/Z^{(2)}$. This is the output with $n-1$ fair endpoint inputs and the remaining residue weights proportional to $1/\ell_{d_j}$, splitting residue zero equally between its endpoints. It satisfies $\sum q^2=1/Z^{(2)}$ and $\sum p q\ge1/Z^{(2)}$. The identity $\sum p^2=\sum q^2+2\sum q(p-q)+\sum(p-q)^2$ proves the minimum and gives $p=q$ at equality in the symmetric class. Strict reflection comparison gives the same equality characterization without the symmetry restriction.

To recover the input laws put $\zeta=e^{i\pi/r}$. A probability polynomial $P(z)=\sum_{k=0}^r p_k z^k$ can vanish at $\zeta$ only if all its interior coefficients are zero, since all $\Im\zeta^k$ are strictly positive for $0<k<r$. Vanishing then forces the fair endpoint polynomial $(1+z^r)/2$, with a simple zero at $\zeta$. The output just constructed has a zero of multiplicity $n-1$ there, since its remaining factor has positive interior coefficients. Hence exactly $n-1$ inputs have the fair endpoint law and the last is determined by division. Finally $\ell_d=4^{-d}\binom{2d}d$ and $\ell_n/\ell_{n-1}=(2n-1)/(2n)$. Computing $1/Z^{(2)}$ and the individual weights gives (5). ∎

## 8. Scope and research record

The unrestricted Shannon conjecture for all finite $n,r$ remains open in this manuscript. In particular, stability in (4) controls distances on the scale of the entire alphabet. A fixed positive probability on the symbol $1$ costs only $1/r$ in that distance. Such configurations explain why (3) alone does not imply Theorem 1.1. In (20) the strict change on the finer scale $1/(rn)$ is what produces exact equality.

The three main proofs are analytic and are accompanied by a Lean 4 formalization (`formal/`) verifying Theorems 1.1–1.3 against Lean's standard axioms. The accompanying finite branch-and-bound certificates establish additional parameter values and restricted three-summand models. This anonymous research manuscript has not undergone independent peer review. In the course of this investigation, the core manuscript, mathematical arguments, and computational verification materials were developed with GPT-6.2 Astra, and the Lean 4 formalization was completed with GPT-6.2 Sol and Gemini 4 Neon.

## References

1. M. Kovačević, “On the maximum entropy of a sum of independent discrete random variables,” *Theory of Probability and Its Applications* **66** (2021), 482–487. [Journal DOI](https://doi.org/10.1137/S0040585X97T99054X) · [Author's preprint](https://arxiv.org/abs/2008.01138)
2. M. Kovačević, “Maximum entropy of sums of independent ternary random variables,” *Statistics & Probability Letters* **238** (2026), article 110867. [Journal DOI](https://doi.org/10.1016/j.spl.2026.110867) · [Author's preprint](https://arxiv.org/abs/2605.11831)
3. L. A. Shepp and I. Olkin, “Entropy of the sum of independent Bernoulli random variables and of the multinomial distribution,” in *Contributions to Probability*, Academic Press, 1981, 201–206. [Publisher DOI](https://doi.org/10.1016/B978-0-12-274460-0.50022-9)
4. D. J. Kleitman, “On a combinatorial conjecture of Erdős,” *Journal of Combinatorial Theory* **1** (1966), 209–214. [Journal DOI](https://doi.org/10.1016/S0021-9800%2866%2980027-3)
5. E. Ordentlich, “Maximizing the entropy of a sum of independent bounded random variables,” *IEEE Transactions on Information Theory* **52** (2006), 2176–2181. [Journal DOI](https://doi.org/10.1109/TIT.2006.872858)
6. Y. Yu, “Maximum entropy of sums of symmetric and bounded random variables: a short derivation,” *IEEE Transactions on Information Theory* **54** (2008), 1818–1819. [Journal DOI](https://doi.org/10.1109/TIT.2008.917660)
7. P. Jacquet and W. Szpankowski, “Entropy computations via analytic depoissonization,” *IEEE Transactions on Information Theory* **45** (1999), 1072–1081. [Journal DOI](https://doi.org/10.1109/18.761251)

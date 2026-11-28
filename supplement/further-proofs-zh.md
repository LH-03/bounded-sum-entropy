# Additional structural results with proofs in Chinese

Anonymous companion to *Maximum Shannon entropy for bounded integer sums with many summands*, version 1.0, 28 November 2026. These additional proofs retain their original equation labels. They are independent of the three main theorems as proof inputs. Sections 21 and 22.6 use results proved in the English manuscript.

| Result | Where to find it |
|---|---|
| Uniform total residue gives a sharp bound on the average conditional variance, with equality cases | Section V |
| With one prescribed uniform residue law and fixed total mean, endpoint coins optimize the other users | Section 15 |
| Exact Shannon optimum for three or four users with uniform total residue, including the continuous analogue | Section 16 |
| A sufficient condition on a single, nearly candidate input, at any number of users | Section 17 |
| A universal bound on the number of users putting positive mass at every symbol. For all sufficiently large numbers of users that bound is two, uniformly in the alphabet | Sections 21 and 22.6 |

本文保留这些独立结果的中文推导，供进一步研究使用。记 $S=\sum X_i,T=S/r,J=S\bmod r,K=\lfloor T\rfloor,U_i=X_i/r,Y_i=X_i\bmod r$，$h_m=H(\operatorname{Bin}(m,1/2))$，$Z_1=e^{h_n}+(r-1)e^{h_{n-1}}$。文中 (30)、(31) 分别是[英文正文](../paper.md)定理 1.2 的式 (3)、(4)。以下 (5)、(7) 属于本文件的独立编号。其余公式编号以所在文件为准。

## V. 均匀总余数下的平均条件方差及等号

若 $J$ 均匀，写 $L=n/4-\mathbb E\operatorname{Var}(T\mid J)$。将每位输入与其反射平均，改变量记为波浪号，仍有均匀总余数。正文引理 3.1 的傅里叶比较在 $\delta=0$ 时给出 $L\ge\widetilde L$，此步对任意输入成立。事实上两频率和之差在实轴上非负且在零处为零，二次系数即 $L-\widetilde L$，无需预先满足熵预算。记 $t_i=\Pr(Y_i\ne0)$。

在对称律下，条件于每位输入的一对反射位置。归一化位置为 $b_i,1-b_i$，$0\le b_i\le1/2$，两方向公平。$b_i=0$ 对应端点，$m$ 表示本次抽取中 $b_i>0$ 的人数。记 $d_J=n-\mathbf1_{J\ne0}$、$V=K-d_J/2$，对给定位置组 $O$ 令

$$ d(O)=-\mathbb E[V^2-d_J/4\mid O]. $$

计算此量时可先删去所有 $n-m$ 个端点输入，并在 $d_J$ 中把 $n$ 改成 $m$。被删去的独立公平二项变量的方差与扣除项恰好抵消。若 $m=0$ 则 $d(O)=0$。

若 $m>0$，有 $d(O)\ge\tfrac12\Pr(J=0\mid O)$。给一位内部输入加正文引理 2.2 的微小对称噪声。在原值为整数 $k$ 的地方，两个相邻 bin 的二次检验 $(k-d/2)^2-d/4$ 的平均，比原检验恰好多 $1/2$。在其他地方检验相同。正文引理 2.2控制扰动后的期望。于是

$$
 \widetilde L=(1-\widetilde w_0)/4+\Gamma,\quad
 \Gamma=\mathbb E d(O)+\mathbb E(\mathbb E[V\mid J])^2\ge0,
 \quad\mathbb E d(O)\ge
 \tfrac12\!\left[\widetilde w_0-\prod_i(1-t_i)\right]. \tag{5}
$$

判定 $m>0$ 且 $d(O)=0$ 的位置组时，无质量落在整数上。集中引理中，平方距离在每个严格向外的层上都有正增量。故最外侧 bin 必与公平 $B_{m-1}$ 等重，特别是整数部分为零的概率为 $2^{1-m}$。$m=1,2$ 时分别由常值或对称性直接成立。$2^m$ 个等权符号选择中恰有两个使和小于一。令 $b=\sum_{b_i>0}b_i$。首先必须 $b<1$。由全部选低点的配置把第 $i$ 位换成高点，仍小于一等价于 $2b_i>b$，同时换两位的和至少为 $2-b>1$。因此存在唯一一位 $i_0$ 满足 $b_{i_0}>\sum_{i\ne i_0}b_i$。当 $b_{i_0}=1/2$ 时，两次符号选择可以给出同一位置，计数仍正确。

写低点符号为 $\sigma_i=+1$，高点为 $-1$。非端点的合计位移 $D=\sum\sigma_i b_i$ 与 $\sigma_{i_0}$ 同号，且 $0<|D|<1$。定义 $h(0)=0$，$h(j)=j/r-1/2$ 对 $j>0$。于是 $h(J)=D-\sigma_{i_0}/2$。删去端点硬币后，$K$ 只计除 $i_0$ 外取高点的人数。由独立公平符号直接得到

$$
 \mathbb E[Vh(J)\mid O]=-\tfrac12\sum_{i\ne i_0,\,b_i>0} b_i .
 \tag{7}
$$

对 $m\ge2$，右边至多 $-1/(2r)$。而全部位置组混合后，(5) 给出 $|\mathbb E[Vh(J)]|\le\sqrt{\Gamma}/2$。

于是均匀 $J$ 时，$\mathbb E\operatorname{Var}(T\mid J)\le(n-1+1/r)/4$。等号时 $\Gamma=0$，式 (7) 迫使至多一人可以取严格内部符号。独立性及均匀余数确定这一位的余数律。其余端点硬币以及特殊人在余数为零时的端点硬币，均由条件方差等号确定为公平。这一组合确实达到等号。

## 15. 所有人数下的一条独立解析结论

若某指定发送者的余数均匀，允许零余数时以任意概率 $a$ 选上端点。固定这位发送者的分布，并固定其余 $m=n-1$ 位的归一化均值之和 $mp$。此时让其余各位都采用参数 $p$ 的端点硬币即可最大化香农熵。证明也解释了均匀余数的作用。

令 $B(k)$ 为 $\operatorname{Bin}(m,p)$ 的质量，$A(k)=(1-a)B(k)+aB(k-1)$。以上端点方案的输出作为参考律，在零余数和非零余数的负对数代价分别记 $u_k=-\log[A(k)/r]$、$v_k=-\log[B(k)/r]$。其他人合计发整数 $x$ 时，把这个代价对特殊发送者取期望，记为 $C(x)$。令 $\alpha=(1-a)/r,\gamma=a/r,b=1/r$。在每两个相邻格点 $kr,(k+1)r$ 之间，内部 $s=1,\ldots,r-1$ 的 $C(kr+s)$ 关于 $s$ 为仿射，其表达式为

$$ [\alpha+(r-s-1)b]v_k+[\gamma+(s-1)b]v_{k+1}+b u_{k+1}. $$

格点的值为 $C(kr)=\alpha u_k+\gamma u_{k+1}+(r-1)b v_k$。左格点的实际值减去内部直线的外推值为 $\alpha[(u_k-v_k)-(u_{k+1}-v_{k+1})]\ge0$，因为 $A(k)/B(k)$ 递增。右端相应差为 $\gamma[(u_{k+2}-v_{k+1})-(u_{k+1}-v_k)]\ge0$，因为 $A(k+1)/B(k)$ 递减。这两条单调性都由二项概率的相邻比得到。格点序列 $C(kr)$ 凸，因为 $A,B$ 都是对数凹的硬币和分布。故格点值的分段直线插值是 $C(x)$ 的凸上界。先把普通输入按各自均值换成端点硬币，再在固定总均值下把参数平均，均增加该凸上界的期望。最终参考律就是替换后的输出，所以其熵给出精确可达上界。$p,a$ 位于开区间时上述分数均有限，边界参数由连续性取得。

## 16. 三人和四人的均匀总余数问题

**定理 K。** 写 $h_d=H(B_d)$。设 $n\in\{3,4\}$，$r\ge2$，$S\bmod r$ 均匀。则

$$
\max H(S)=\log r+\frac{h_n+(r-1)h_{n-1}}r. \tag{14}
$$

等号要求 $n-1$ 人公平取端点。剩下一人的每个内部符号概率为 $1/r$，两个端点各为 $1/(2r)$，只允许互换人的次序。假设只约束总和。例如模 $8$ 时，一人均匀选 $0,2,4,6$，另一人均匀选 $0,1$，二者已经能联合造出均匀余数。允许任何独立因子分解是本节所处理的困难。

### 16.1. 一个记录端点偏置的方差界

沿用 $T=S/r$、$J=S\bmod r$、$K=\lfloor T\rfloor$、$w=1/r$、$d_j=n-\mathbf1_{j\ne0}$。定义

$$
 V_j=\operatorname{Var}(K\mid J=j),\quad
 G=\frac{n-1+w}{4}-\sum_j w V_j,\quad
 A=\prod_i\Pr(Y_i=0),\quad d_i'=\Pr(U_i=1\mid Y_i=0)-\frac12 .
$$

若端点事件为空，取 $d_i'=0$。这里 $A$ 是所有人同时使用端点的概率，$A\le w$。设 $\rho_i$ 为 $Y_i$ 的律，$\rho_{-i}$ 为其他人余数和的律。定义一个有符号向量 $v_i$，做法是先用 $U_i-1/2$ 对原分布加权，再将所得余数向量与它在 $j\mapsto-j$ 下的反射取平均。特别地 $v_i(0)=\Pr(Y_i=0)d_i'$。令

$$
 B=r\sum_i\big[(v_i*\rho_{-i})(0)\big]^2 .
$$

则对任意人数都有

$$ G\ \ge\ (w-A)/2+B. \tag{15} $$

证明采用正文引理 3.1 的独立反射平均。用波浪线表示反射后的变量。由于 $\prod_i\mathbb E e^{2\pi i kU_i}=0$ 对每个非平凡频率成立，将任意一批输入反射或与其反射平均，仍使总余数均匀。对称输入满足 $\widetilde G\ge(w-A)/2$，见 (5)。对一般输入，用全方差公式和有限群 Parseval 恒等式写

$$
G=\frac{n-1+w}{4}-\operatorname{Var}T+
  \sum_{k=1}^{r-1}\big|\mathbb E[(T-\mathbb ET)e^{2\pi i kT}]\big|^2 .
$$

第一项和方差之差在由对称律换回原律时增加 $\sum_i(\mathbb E U_i-1/2)^2$。对 $k\ne0$，写 $\psi_i(t)=\mathbb E e^{it(U_i-1/2)}=c_i(t)+i b_i(t)$。反射平均把 $\psi_i$ 换成其实部 $c_i$。若在 $t=2\pi k$ 有两位以上的因子为零，则真与对称乘积的一阶导数都为零。若恰有第 $i$ 位为零，真与对称乘积的一阶导数模方之差为

$$
 (c_i'^2+b_i'^2)\prod_{\ell\ne i}|\psi_\ell|^2-
 c_i'^2\prod_{\ell\ne i}c_\ell^2
 \ \ge\ b_i'^2\prod_{\ell\ne i}|\psi_\ell|^2 .
$$

这里 $b_i'(2\pi k)=(-1)^k\widehat v_i(k)$，且导数模正是 Parseval 式中的相关量模，因为乘积在该点为零。把这条估计对频率求和，加上零频率的均值平方，得到 $G-\widetilde G\ge r\sum_{i,j}[(v_i*\rho_{-i})(j)]^2$。只取 $j=0$ 即得 (15)。

令 $\delta=(w-A)/w$。在 $\delta<1/16$ 时还有

$$ A\sum_i(d_i')^2\ \le\ \frac85 B+\frac n{20}(w-A). \tag{16} $$

为证此式，写 $z_i=(v_i*\rho_{-i})(0)$。在第 $i$ 人原余数和反射余数的两个模型中，$J=0$ 的概率都是 $w$，而所有人使用端点的概率都是 $A$。两模型都保留原变量的加权因子 $U_i-1/2$，只反射其余数坐标。于是 $z_i=A d_i'+(w-A)e_i$，其中 $|e_i|\le1/2$。用 $(x-y)^2\le(3/2)x^2+3y^2$，再用 $1/(1-\delta)\le16/15$ 和 $\delta/(1-\delta)\le1/15$，即得 (16)。

### 16.2. 从平均条件方差到精确香农熵

记 $\beta_2=\log2,\ \beta_3=(\log3)/2,\ \beta_4=\log(3/2)$，并设 $\eta_2=\eta_3=0,\ \eta_4=\log(32/27)$。对 $d=2,3,4$，公平二项律的负对数可以精确写为常数加

$$ \beta_d(k-d/2)^2+\eta_d\mathbf1_{k\in\{0,d\}}. $$

设 $P$ 是 $\{0,\ldots,d\}$ 上均值为 $\mu$ 的任意律。公平二项律的中心矩母函数为 $\cosh(t/2)^d\le e^{dt^2/8}$。指数倾斜给出 $D(P\Vert b_d)\ge 2(\mu-d/2)^2/d$。因为 $\beta_d<2/d$，把相对熵从交叉熵中扣除，得到

$$
 H(P)-h_d\le \beta_d(\operatorname{Var}P-d/4)
       +\eta_d[P\{0,d\}-2^{1-d}]. \tag{17}
$$

令 $\beta=\beta_{n-1}$，$P_j$ 是 $K\mid J=j$ 的律。对所有 $j\ne0$，(17) 直接适用且 $\eta_{n-1}=0$。故超出 (14) 右侧的量至多为 $-\beta G+R_0$，其中

$$ R_0=w\{H(P_0)-h_n-\beta(V_0-n/4)\}. $$

若 $\delta\ge1/16$，则 $G\ge w/32$。对任意整数律 $P$，用以其均值为中心的离散高斯作参考，再用高斯 Poisson 求和，可得

$$ H(P)-\beta\operatorname{Var}P
\le \tfrac12\log(\pi/\beta)+
\log\!\left(1+\frac{2e^{-\pi^2/\beta}}{1-e^{-3\pi^2/\beta}}\right).
$$

右边减去 $h_n-\beta n/4$ 后，$n=3$ 时小于 $0.0201<\beta_2/32$，$n=4$ 时小于 $0.0138<\beta_3/32$。这里可直接代入 $h_3=\log8-\tfrac34\log3$ 和 $h_4=\log8-\tfrac38\log6$。故此情形 $R_0<\beta G$。

若 $\delta<1/16$，给定 $J=0$ 后，所有人都取端点的部分占 $A/w$，其中的和是独立端点硬币之和。混合律的方差至少为各部分方差的加权平均。因此

$$ w(n/4-V_0)\le (n/4)(w-A)+A\sum_i(d_i')^2 . $$

在 $n=4$ 时，$S$ 位于全局两端只能来自上述端点部分。令 $a_i=1/2+d_i'$。展开 $\prod_i a_i+\prod_i(1-a_i)=1/8+\tfrac12\sum_{i<j}d_i'd_j'+2\prod_i d_i'$。由 $|d_i'|\le1/2$ 及算术几何平均，超出 $1/8$ 的部分至多 $(7/8)\sum_i(d_i')^2$。所以 $w[P_0\{0,4\}-1/8]\le(7/8)A\sum_i(d_i')^2$。

取 $\Delta=\beta-\beta_n$、$c=\Delta+(7/8)\eta_n$。由 (16)、(17)，

$$ R_0\le [n\Delta/4+nc/20](w-A)+(8c/5)B . $$

两个系数分别严格小于 $\beta/2,\beta$。例如在较紧的 $n=4$ 情形，左侧系数分别小于 $0.203,0.469$，相应右侧大于 $0.274,0.549$。由 (15)，只要 $G>0$ 便有 $R_0<\beta G$。$G=0$ 的全部输入已在本文件 V 节刻画，代入即达到 (14)。定理 K 得证。

### 16.3. 连续区间上的对应结论

令独立 $U_i\in[0,1]$ 可取任意实数，$T=\sum U_i$，且小数部分 $Y=\{T\}$ 在 $[0,1)$ 均匀。则三人或四人时，微分熵的精确上界为 $h_{n-1}$，等号要求一个 $[0,1]$ 上的均匀输入和 $n-1$ 个公平端点硬币。

对任意有限 $n$，(15) 中逐频率比较同样适用于整数频率 $k\in\mathbb Z\setminus\{0\}$。$Y$ 均匀，所以条件均值是圆周上有界的 $L^2$ 函数，Parseval 级数收敛；于是 $\mathbb E\operatorname{Var}(T\mid Y)$ 不超过反射平均后的对应值。对称模型也有均匀小数部分，几乎处处避开整数。正文引理 2.2 用二次检验给出 $\mathbb E[(\lfloor T\rfloor-(n-1)/2)^2]\le(n-1)/4$，故平均条件方差至多 $(n-1)/4$。条件于 $Y=y$ 的整数部分只有 $0,\ldots,n-1$。对 $n-1=2,3$ 套用 (17) 并积分即得熵界，这里 $h(T)=H(\lfloor T\rfloor\mid Y)$，因为小数部分的密度为一。即使某些输入带原子，总和也由这 $n$ 段上的条件概率给出密度。

如果达到等号，对称模型中二次检验没有亏损，且 $\mathbb E[\lfloor T\rfloor-(n-1)/2\mid Y]=0$。固定各人的反射位置组后，本文件 V 节的公平符号计数和 (7) 原样适用，那里只在估计偏离等号的大小时才需要格距 $1/r$。若有两位使用严格内部位置，(7) 给出严格负的贡献，与条件均值为零矛盾。因独立性，只有一位可能用内部位置。均匀小数部分确定此人为连续均匀律，余下硬币由方差等号确定为公平。连续上界覆盖非对称输入，带有均匀小数部分的假设。[Ordentlich 的连续对称定理](https://doi.org/10.1109/TIT.2006.872858)

## 17. 只需检查一位发送者的充分条件

**定理 L。** 设 $n\ge3,r\ge2$，取任意 $1\le\lambda\le2^{1/n}$。写 $b=(r-1+\lambda)^{-1}$，令 $g(0)=g(r)=\lambda b/2,\ g(j)=b$ 对 $0<j<r$。如果某位发送者的概率表 $f$ 满足

$$
 \max_{0\le j\le r}\left|f(j)/g(j)-1\right|
 \le \frac{b}{200n(n+1)}, \tag{18}
$$

那么其余 $n-1$ 位任意选取独立分布，仍有 $H(S)\le\log Z_1$。全局等号仍然只有正文式 (2) 的输入组合。这个条件允许指定的这一位逐个调整其所有符号的概率，也允许其他所有人各自偏置、各自使用整个字母表。

它确实包含原猜想指定的特殊输入。令 $\lambda_*=\exp(h_n-h_{n-1})$。若 $X$ 是 $n$ 枚公平硬币中的第一枚，$B_n$ 是它们的和，则 $h_n-h_{n-1}=I(X;B_n)=\mathbb E D(\mathrm{Bern}(B_n/n)\Vert\mathrm{Bern}(1/2))$。展开 $\frac12[(1+z)\log(1+z)+(1-z)\log(1-z)]$，所有偶次幂系数均非负，其和为 $\log2$。在 $|z|\le1$ 上该函数至多为 $(\log2)z^2$。取 $z=2B_n/n-1$，得到 $1\le\lambda_*\le2^{1/n}$。$\lambda=1$ 则给出均匀余数、平分端点的分布。

### 17.1. 端点化所需的凸上界

写 $m=n-1$，其他人的归一化均值之和为 $mp$。先假设 $p\in[1/6,5/6]$。若指定输入为 $f$，令 $Q_f$ 为此人加 $m$ 枚参数均为 $p$ 的端点硬币时的输出，$C_f(x)=\sum_j f(j)[-\log Q_f(x+j)]$。普通人发送总额 $x$ 时，这就是在参考律下的期望代价。我们证明 $C_f$ 在端点格 $0,r,\ldots,mr$ 上凸，格点线性插值在整个整数域内盖住 $C_f$。

先取 $f=g$。写 $B(k)=\Pr(\mathrm{Bin}(m,p)=k)$，$A(k)=[B(k)+B(k-1)]/2$，$u_k=-\log(\lambda bA(k))$、$v_k=-\log(bB(k))$，$d_k=u_k-v_k$。每段的内部直线和格点公式与第 15 节相同，这里 $\alpha=\gamma=\lambda b/2$。在 $kr$ 处，格点值减去该段内部直线的左外推值为

$$
 \frac{\lambda b}2(d_k-d_{k+1})+(\lambda-1)b\,d_{k+1}
 =\frac{\lambda b}2\left[\log(R_{k+1}/R_k)-2(1-1/\lambda)\log R_{k+1}\right],
$$

其中 $t=(1-p)/p,\ R_k=(\lambda/2)(1+tk/(n-k))$。右端点由反射 $p\mapsto1-p$ 得到同一估计。下节证明方括号至少为 $1/(10n)$，因此在每个内部整数处，格点弦高于内部直线至少 $b/(20n)$。

对满足 (18) 的 $f$ 写 $\epsilon=b/[200n(n+1)]$。每个 $Q_f/Q_g$ 都是各项 $f(j)/g(j)$ 的加权平均，故相应对数代价之差至多 $2\epsilon$。对所有输出格点，$Q_g/b$ 都在 $[6^{-m}/2,2]$ 内，因此减去共同常数后，代价的极差小于 $2n$。由 $\sum_j|f(j)-g(j)|\le\epsilon$ 得 $|C_f(x)-C_g(x)|\le2(n+1)\epsilon$。格点弦与内部值的差最多损失 $4(n+1)\epsilon<b/(20n)$。格点本身的凸性也保留。事实上，$C_f(kr)$ 是若干负对数序列加常数的正组合，涉及 $B(k)$ 以及 $f(0)B(k)+f(r)B(k-1)$ 和它的平移。后者归一化后是二项律与一枚硬币的卷积，这些序列都对数凹。

在所得凸上界中，先把每个普通输入按其自身均值改成端点硬币，再把所有硬币的参数改成共同均值 $p$，期望只会上升。第二步可由两参数平均证明，固定两参数之和后，乘积的系数是凸函数的二阶差分。反复平均并取极限即得。最终总额只在端点格上，参考律就是 $Q_f$。所以固定 $f,p$ 时，其他人使用同参数端点硬币使香农熵达到最大值。含 $n-1$ 位端点发送者的上界和等号输出已由补充 F.1 的端点面证明确定。

### 17.2. 对全部人数成立的标量估计

所需证明的是 $0\le k\le n-2$、$1/5\le t\le5$ 时

$$ n\log(R_{k+1}/R_k)-\tfrac75\log_+\!\big[2(1+t(k+1)/(n-k-1))/3\big]\ge1/10, \tag{19} $$

其中 $\log_+x=\max(0,\log x)$。这是充分条件，因为 $\lambda\le4/3$ 且 $2n(1-1/\lambda)\le2\log2<7/5$。

令 $j=n-k-1$、$x=1+t(n-j)/j$、$y=x-1$。由 $\log z\ge1-1/z$，第一项至少为

$$ E=\frac{tn^2}{(j+1)[j+t(n-j)]}
 =\frac{(t+y)^2}{t(1+y)(1+1/j)} . $$

当 $x\le3/2$，有 $E\ge\min(t,1)\ge1/5$。当 $j\ge3$ 且 $3/2\le x\le6$，有 $E\ge3(1-1/x)$，因为 $(t+y)^2\ge4ty$。这一界减去 $(7/5)\log(2x/3)$ 的最小值在两个端点之一，均大于 $1/2$。当 $j\ge3$ 且 $x\ge6$，因 $y\ge5$，$(t+y)^2/t$ 在所给 $t$ 区间内最小于 $t=5$。于是 $E\ge(3/20)(x+8+16/x)$。利用 $\log(2x/3)\le\log(20/3)+(x-10)/10$，相减所得至少为 $x/100+12/(5x)-0.06>1/10$。若 $j\le2$ 且 $n\ge32$，有 $E\ge n^2/[3(n+8)]\ge4n/15$，而被减项至多为 $(7/5)\log(10n/3)$。在 $n=32$ 差大于一，此后递增。

余下的有限范围也可以完全用有理数检验。写 $a=(k+1)/(n-k-1)>c=k/(n-k)$，$x=1+at$。$\log[(1+at)/(1+ct)]$ 递增。再减去 $h\log(1+at)$，其导数的分子是 $(1-h)a-c-hact$，至多由正变负。取 $h=7/(5n)$，故 (19) 左边的最小值在 $t=1/5$ 或 $5$。以下完整检查包含 $3\le n\le31$ 的全部 $928$ 个端点比较。$n\log(1+1/(9n))\ge n/(9n+1)>1/10$。

~~~python
from fractions import Fraction as F
for n in range(3, 32):
    for k in range(n - 1):
        for t in (F(1, 5), F(5)):
            x = 1 + F(k + 1, n - k - 1) * t
            y = 1 + F(k, n - k) * t
            assert (x / (y * (1 + F(1, 9*n))))**(5*n) >= max(1, (F(2, 3)*x)**7)
~~~

### 17.3. 排除均值过于偏向一端的输入

最后核实竞争者必在已处理的均值范围。$U_*=X_*/r$ 在参考边际 $g$ 下的方差为 $1/12+[1/r+\lambda-1]/[6(r+\lambda-1)]\le1/6$。在 $f$ 下计算到 $1/2$ 的均方距离，可知方差至多 $1/6+\epsilon/4$。其余人的方差之和至多 $mp(1-p)$。为整数和加独立的 $[-1/2,1/2]$ 均匀噪声并应用高斯最大熵性，得到 $H(S)\le\tfrac12\log[2\pi e(\operatorname{Var}S+1/12)]$。因此若 $H(S)\ge\log Z_1\ge\log(r e^{h_m})$，就必须有

$$ mp(1-p)\ge e^{2h_m}/(2\pi e)-3/16-\epsilon/4>5m/36. $$

最后一项对 $m=2,3$ 可代入 $e^{2h_2}=8,\ e^{2h_3}=64/3^{3/2}$。对 $m\ge4$，香农熵不小于二阶 Rényi 熵，故 $e^{2h_m}\ge[4^m/\binom{2m}{m}]^2\ge3m+1$，最后一步从 $m=1$ 起归纳可得。用 $2\pi e<17.1,\ \epsilon/4<1/1000$ 即足够。这就迫使 $1/6<p<5/6$，定理 L 得证。若原输入达全局等号，交叉熵界也必须取等，即输出为端点化后的 $Q_f=q_1$。正文第 7 节的根分解恢复全部输入。

## 21. 使用全部符号的发送者人数有绝对上界

**定理 O。** 存在绝对常数 $C_*$，使得对所有 $n,r\ge2$、每一个无条件香农全局最大点，满足 $\Pr(X_i=j)>0$ 对所有 $0\le j\le r$ 成立的发送者至多有 $C_*$ 人。每一人都必须使用两个端点，所以其他每人至少舍弃一个内部符号。$C_*$ 不依赖人数或字母表。结合正文定理 1.2，第 22.6 节将充分大人数下的上界降为二。猜想要求这一人数恰为一，且其余人舍弃全部内部符号。

首先，若某人缺少一个端点，可将其支撑平移到 $[0,r-1]$ 内，再给此人加一枚独立的公平 $0,1$ 硬币。原总和与平移一格的总和具有不同的有限分布，由严格凹性，混合后熵严格上升。故全局最大点每人均用两端点。另记

$$ D=\sum_i(1/4-\operatorname{Var}U_i),\qquad U_i=X_i/r . $$

正文式 (2) 的方案至少能达到 $\log r+h_{n-1}$。对整数总和使用第 17.3 节的高斯熵界，再用 $h_m=\tfrac12\log(\pi e m/2)+O(m^{-1})$，得到 $D\le D_0$，其中 $D_0$ 是绝对常数。相同的高斯熵界还给出 $e^{H(S)}\le C r\sqrt n$。

### 21.1. 将一组非实根换成任意概率分布

固定所有具有全支撑的发送者，记其集合为 $F$、大小为 $m$。将它们的概率多项式之积写成 $R(z)L(z)$；$R$ 收集全部实根，$L$ 收集全部非实根，均在 $1$ 处归一化。实根必为负数，所以 $R$ 本身是独立硬币和的概率多项式。令 $K=\deg L$，按重数计根，$L$ 可能有负系数。若 $Q$ 是 $\{0,\ldots,K\}$ 上的任意概率多项式，记 $S_{\rm rest}$ 为其余人的和。在全局最大点有

$$ H(S)\ge H(S_{\rm rest}+Z_R+Z_Q), \tag{27} $$

其中右边各变量独立，后两项分别具有 $R,Q$ 所表示的律。证明时把 $L$ 换成 $(1-t)L+tQ$。对充分小的 $t>0$，这个多项式保持次数，每个非实根簇保留原来总重数的非实根，成共轭对出现。给各原发送者按原有数目分配这些共轭对，并原样放回各自的实根，最后逐个在 $1$ 处归一化。所得实多项式的系数趋向原系数，即使不同人共享重根也成立。原系数严格为正，故小 $t$ 时仍是可用输入。输出沿原输出与 (27) 右侧输出的直线移动。若右侧熵更大，凹性会立即提高原熵。取 $Q$ 均匀得到 $K+1\le e^{H(S)}\le C r\sqrt n$。

### 21.2. 高方差需要足够多的非实根

我们证明

$$ K\ge c\,mr-Cr, \tag{28} $$

其中 $c>0,C$ 为绝对常数。先考虑 $r\ge16$。取固定光滑函数 $0\le\chi\le1$，在 $[-1/16,1/16]$ 上为一，在 $[-1/8,1/8]$ 外为零。若 $P_i$ 为第 $i$ 人的概率多项式，$\log P_i(e^t)$ 的二阶导数是以 $e^{tX_i}$ 倾斜后的方差。$|t|\le1/r$ 时，倾斜律对原律的密度处处至少为 $e^{-1}$；由方差是到常数的最小均方距离，倾斜方差至少是原方差的 $e^{-1}$ 倍。于是

$$
\int\chi(t)\sum_{i\in F}(\log P_i(e^t))''\,dt
\ge \frac{2}{er}\sum_{i\in F}\operatorname{Var}X_i
\ge \frac{2r}{e}(m/4-D_0).
$$

每个负实根 $-u$ 对左边的贡献至多 $1/16$，因为 $(\log(e^t+u))''\le1/4$，积分区间长 $1/4$。每个非实根 $\xi$ 的贡献绝对值至多为常数 $C_\chi$。两次分部积分后，只需界定 $\int\chi''(t)\log(|e^t-\xi|/(1+|\xi|))\,dt$。若 $|\xi|\notin[1/2,2]$，对数在积分区间上一致有界；余下情形用 $|e^t-\xi|\ge|e^t-|\xi||\ge c_1|t-\log|\xi||$，对数奇点可一致积分。比较 $1/(2e)>1/16$ 即得 (28)。

若 $2\le r\le15$，用 $t=0$ 处的根公式 $\operatorname{Var}X_i=\sum_{\xi}\Re[-\xi/(1-\xi)^2]$。实根至多贡献 $1/4$。非实根满足 $|\arg\xi|\ge\pi/r$，因为更小角度处所有非零单项式落入同一张角小于 $\pi$ 的扇形。故每根贡献至多为 $1/[4\sin^2(\pi/30)]$。再用 $\sum_{i\in F}\operatorname{Var}X_i\ge r^2(m/4-D_0)$ 和 $r\ge2$，整理仍得 (28)。结合 (27)，已有 $m=O(\sqrt n+1)$。

### 21.3. 加一份均匀噪声后的熵下界

**引理。** 设 $N$ 个独立输入的归一化方差亏损之和至多为固定的 $D_0$，再加独立的 $U^{(r)}\sim\mathrm{Unif}\{0,\ldots,r-1\}$。当 $N$ 足够大时，

$$
H\!\left(\sum_{i=1}^N X_i+U^{(r)}\right)
\ge \log r+\tfrac12\log(\pi e N/2)-C(D_0)/N . \tag{29}
$$

这一误差对 $r$ 一致。下面给出证明，因为把误差做到 $1/N$ 是从根数界得到绝对人数界所需的步骤。

按 $U_i$ 的最近端点定义一个硬币，高端概率记 $p_i$，中点可固定分给任一侧。写 $d_i=\mathbb E\min(U_i,1-U_i)$。有 $\sum d_i\le2D_0$、$|p_i-\mathbb E U_i|\le d_i$、$\sum(p_i-1/2)^2=O_{D_0}(1)$。因此 $p_i\notin[1/4,3/4]$ 的人数为 $O_{D_0}(1)$。先删去这些人只会降低熵，把人数减去常数对 (29) 的主项影响为 $O_{D_0}(1/N)$。下文以 $N$ 表示余下人数。为每人独立预抽低区和高区各一个条件位置，以独立参数 $p_i$ 的硬币在二者中选择。令 $a_i\in[0,1]$ 为两位置之间的归一化距离，$D'=\sum(1-a_i)$。由两区概率均至少 $1/4$，$\mathbb E D'\le4\sum d_i$。各间距独立且 $0\le1-a_i\le1$，故 $\mathbb E(D')^2=O_{D_0}(1)$。

记硬币正面数为 $J$，赔率 $v_i=p_i/(1-p_i)\in[1/3,3]$。给定 $J=k$ 的正面集合在 $k$ 元子集上按 $\prod_{i\in A}v_i$ 加权。存在随机嵌套链 $A_0\subset A_1\subset\cdots\subset A_N$，其第 $k$ 项正是上述条件分布。可以先抽与 $J$ 及预抽位置独立的这条链，再使用 $A_J$。另外，每个指标进入每个指定位置的概率至多为 $9/N$。

为验证这两点，记 $e_k$ 为所有赔率的第 $k$ 个初等对称多项式，$e_k^{(-i)}$ 略去第 $i$ 个，越界取零且 $e_0=1$。第 $i$ 项在相邻两层的入选概率之差是

$$
\delta_{i,k}=
\frac{v_i[(e_{k-1}^{(-i)})^2-e_{k-2}^{(-i)}e_k^{(-i)}]}
{e_{k-1}e_k}\ge0 .
$$

方括号的每个单项式系数都非负。在 $e_j^2$ 的单项式中若有 $b$ 个重复指标，其系数为 $\binom{2(j-b)}{j-b}$，而在 $e_{j-1}e_{j+1}$ 中少一层，为 $\binom{2(j-b)}{j-b-1}$。对相邻层先单调耦合第一位的入选指示，再在其他位置上按条件分布耦合。若第一位从无变有，所需剩余子集大小相同，可取同一个；若状态相同，按指标数归纳。连接相邻层的转移核即得所需链。在 $\delta_{i,k}$ 和 $\delta_{j,k}$ 的分子中对调 $i,j$，对应各单项式比值至多为 $9$，因为外部的赔率指数为一，方括号内另一个赔率的指数是 $0,1,2$。由 $\sum_i\delta_{i,k}=1$ 得 $9/N$ 上界。相关的随机覆盖理论也见 Pemantle 和 Peres。[随机覆盖性质](https://www2.math.upenn.edu/~pemantle/papers/concentration.pdf)

固定链和预抽位置后，各层 $k$ 对应的输出是长为 $r$ 的等权整数区间。若第 $i$ 个指标在下一层进入，相邻区间的起点差为 $ra_i$。任一位置由至多 $D'+2$ 个区间覆盖，因为跨越 $l$ 层的起点差至少 $r(l-D')$。给定层 $k$，可能与别层重叠的位置包含在与相邻两个区间的交集中之并，两个重叠比例分别是对应的 $1-a_i$。对链取平均并用 $9/N$ 界，得到

$$ H(J\mid\text{输出、链、预抽位置})\le
 \frac{18}{N}\mathbb E[D'\log(D'+2)]=O_{D_0}(1/N). $$

给定层、链和位置时输出熵恰为 $\log r$，故只需估计 $H(J)$。

设 $\bar p=N^{-1}\sum p_i$，$b=\mathrm{Bin}(N,\bar p)$，$\theta_i=(p_i-\bar p)/\sqrt{\bar p(1-\bar p)}$，则 $\sum\theta_i=0,\ B=\sum\theta_i^2=O_{D_0}(1)$。相对于同参数硬币的乘积律，似然比是 $\prod_i(1+\theta_i Z_i)$，其中 $Z_i$ 为各参考硬币的标准化值。条件于正面数相当于将指标置换平均。在正交乘积基底中取平方范数即得

$$ \chi^2(\mathcal L(J),b)=\sum_{j=1}^N e_j(\theta)^2/\binom Nj=O_{D_0}(N^{-2}). $$

确实，$\left|\prod(1+\theta_i z)\right|\le e^{B|z|^2/2}$，来自 $|1+u|^2\le e^{2\Re u+|u|^2}$。在半径 $\sqrt{j/B}$ 上用 Cauchy 估计，再用 $\binom Nj\ge(N/j)^j$；一级项为零，余下以 $\sum_{j\ge2}(eB/N)^j$ 为界。$B=0$ 时等式直接成立。这种二项比较与 Krawtchouk 展开有关。[Roos 的二项近似](https://doi.org/10.1137/S0040585X9797821X)

对 $\bar p\in[1/4,3/4]$，Stirling 公式给 $\operatorname{Var}_b(-\log b)=O(1)$ 和 $H(b)=\tfrac12\log(2\pi eN\bar p(1-\bar p))+O(N^{-1})$，误差一致。在 $|k-N\bar p|\le N/8$ 上展开到三次，中心二至四阶矩分别为 $N\bar p(1-\bar p),O(N),O(N^2)$；补集由指数尾界控制。二阶矩界亦可由中心区的 $|-\log b(k)-\tfrac12\log N|\le C[1+(k-N\bar p)^2/N]$ 得到。对交叉熵差用 Cauchy–Schwarz，并用 $D(\mathcal L(J)\Vert b)\le\chi^2$，得 $H(J)\ge H(b)-O_{D_0}(N^{-1})$。最后 $(\bar p-1/2)^2=O_{D_0}(1/N)$，从而 (29) 成立。

### 21.4. 把平方根人数界降为常数

已有 $K\le Cr\sqrt n$、$m=O(\sqrt n+1)$。若 $K<r-1$，(28) 已给 $m=O(1)$。其余情形取 $\ell=K-r+1\ge0$，在 (27) 中取 $Z_Q=U^{(r)}+\ell B$，其中 $B$ 为独立公平硬币。令 $Z=S_{\rm rest}+U^{(r)}$，添加独立 $Z_R$ 只会增熵，故 $H(S)\ge H(Z+\ell B)$。有

$$
H(Z+\ell B)-H(Z)=I(B;Z+\ell B)
\ge\frac{\ell^2}{8\operatorname{Var}Z+2\ell^2}.
$$

证明先用二元 Pinsker 不等式得 $I\ge2\operatorname{Var}(\mathbb E[B\mid Z+\ell B])$，再将条件期望向 $Z+\ell B$ 作线性投影，用 $\operatorname{Cov}(B,Z+\ell B)=\ell/4$。上式分母为 $O(nr^2)$。另一方面，对原总和用高斯熵上界，对 $Z$ 用 (29)；当 $n$ 足够大时 $n-m\ge n/2$，所以

$$ H(S)-H(Z)\le\tfrac12\log[n/(n-m)]+O(1/n)\le C(m+1)/n . $$

因此 $(\ell/r)^2\le C(m+1)$，而 (28) 给 $\ell/r\ge cm-C'$。两式合用迫使 $m$ 为绝对有界。余下有界的 $n$ 直接用 $m\le n$ 即可。定理 O 得证。

## 22.6. 人数充分大时，使用全部符号的人至多两位

**定理 O 的加强。** 存在一个与 $r$ 无关的 $n_0$，使所有 $n\ge n_0$ 的无条件最大点均满足 $m\le2$，其中 $m$ 为全支撑发送者数。证明需要 (31) 既约束其余发送者合计的端点距离，又约束各人的均值偏差。

反设有一列 $n\to\infty$ 的最大点满足 $m\ge3$。由第 21 节，可取子列使 $m$ 固定。若 $r$ 有界，正文定理 1.1已经排除此事，故再取子列令 $r\to\infty$。每位普通发送者的归一化律都趋近公平端点律，特殊发送者趋近连续均匀律，均按 (31) 的 $W_1$ 意义理解。因此对任意固定 $\epsilon>0$，任取这些发送者中的一位，$[0,\epsilon r]$ 和 $[(1-\epsilon)r,r]$ 都拥有正的质量下界，允许下界依赖 $\epsilon$。

这样的全支撑概率多项式 $P$ 只有 $o(r)$ 个负实根。以下给出证明。固定 $x\in(0,1)$，由左端质量界，$r^{-1}\log P(x)\to0$；对反转多项式同样成立。又有 $\sup_{|z|=1}|P(z)|\le1$。对 $|z|<1$ 的零点 $\xi$，除去其 Blaschke 因子 $(z-\xi)/(1-\bar\xi z)$ 保持边界模长。固定 $b<1$，$|\xi|\le b$ 时该因子在 $x$ 的模一致小于一。最大模原理及 $\log P(x)=o(r)$ 说明这样的零点只有 $o(r)$ 个。对反转多项式应用同一论证，$|\xi|\ge1/b$ 的零点也只有 $o(r)$ 个。

其次，Poisson–Jensen 不等式给 $\log P(x)\le\int P_x(t)\log|P(e^{it})|\,dt/(2\pi)$，其中 Poisson 核有正下界。由于被积对数非正，其绝对值的圆周积分为 $o(r)$。对每个固定 $k\ge1$，这个对数的第 $k$ 个傅里叶系数，按取共轭的约定，等于

$$ -\frac1{2k}\sum_{\xi}\min(|\xi|,|\xi|^{-1})^k e^{ik\arg \xi}. $$

这可逐因子展开 $\log|1-ze^{it}|$，单位圆零点用径向极限，圆周对数奇点可积。除以 $r$ 后系数趋零。由刚证明的内外根数界，再令 $b\uparrow1$，可去掉权重 $\min(|\xi|,|\xi|^{-1})^k$。所有非平凡角频率都趋零，故零点角度的经验分布趋于圆周均匀分布。角度 $\pi$ 的质量趋零，得到所需负实根数界。因此全支撑组的非实根总数 $K=mr-o(r)$。这一论证只需要两端小区间有质量，允许端点系数本身极小。经典角分布结果可参阅 [Hughes 与 Nikeghbali](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2E7B8102B22B4D5671BDBD1459E49FAF/S0010437X07003302a.pdf/zeros_of_random_polynomials_cluster_uniformly_near_the_unit_circle.pdf)。

取全支撑组以外的普通发送者，人数 $N=n-m-s$，其中 $s=1$ 表示特殊人不在全支撑组，否则 $s=0$。只对这些普通发送者使用 (29) 时，误差可强化为 $o(1/n)$。具体而言，(31) 及正文定理 1.2 的证明给 $\sum d_i=o(1),\ \sum(p_i-1/2)^2=o(1)$。无需删去偏置硬币，且 $\mathbb E[D'\log(2+D')]=o(1)$。第 21.3 节的正交展开此时给 $\chi^2=o(N^{-2})$。为核对二项熵的精度，写 $q=1-p$。在 $p\in[1/4,3/4]$ 上，用 Stirling 公式将 $N D(\mathrm{Bern}(k/N)\Vert\mathrm{Bern}(p))$ 展开至四次、$\tfrac12\log[(k/N)(1-k/N)]$ 至二次，再取二项分布的中心矩，有

$$ H(\mathrm{Bin}(N,p))=\tfrac12\log(2\pi eNpq)
  +\frac{4pq-1}{12Npq}+O(N^{-3/2}). $$

余项由五阶绝对中心矩 $O(N^{5/2})$ 和中央区外指数尾控制。取 $p=\bar p$，则 $(\bar p-1/2)^2=o(1/N)$。故加一份独立 $U^{(r)}$ 后，这 $N$ 人的和 $Z$ 的熵至少为 $\log r+G_N-o(1/n)$。

在 (27) 中仍选择 $Z_Q=U^{(r)}+\ell B$，其中 $\ell=K-r+1=(m-1+o(1))r$。舍掉 $Z_R$ 和可能剩下的特殊发送者只会减熵。由第 21.4 节的二元互信息下界及 $\operatorname{Var}Z\le r^2(N/4+1/12)$，

$$ H(S)\ge\log r+G_n+
 \frac{(m-1)^2-m-s}{2n}+o(1/n). $$

另一方面，(30) 和 $r\to\infty$ 给 $H(S)\le\log r+G_n-1/(2n)+o(1/n)$。于是 $(m-1)^2\le m+s-1$，对每个 $m\ge3,\ s\in\{0,1\}$ 都不成立。反证完成。对于 $m=2,s=0$，这里恰好在 $1/n$ 阶打平，此论证不能再排除第二位全支撑发送者。

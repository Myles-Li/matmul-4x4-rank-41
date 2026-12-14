# Radial evaluations, tangent spaces and the two kernels

Throughout these notes the field is $\mathbb C$. Take an eligible pencil as in [Selection](selection.md), including the possibility of an auxiliary generator. There are $m$ active labels. Until a specific orientation is chosen either total support may be three. The two projections of the incidence are dominant and the restricted formula is exact.

## 1. The general flag

In coordinates use $M:K\to O,\ B\in K\otimes R,\ C\in O^*\otimes R^*$ with all three vector spaces of dimension four. First forms $a_i$ are paired entrywise with coefficient matrices. Set $D_M=\operatorname{diag} a(M)$ on the active terms. Write $V,w$ for the second and test evaluations and $W=w^t$ for synthesis. For $M\in L=S^\perp$ the formula reads

$$
W D_M V(B)=MB,\qquad V^tD_M w(C)=M^t C .
$$

Both $V,w$ are injective, since a kernel would put a rank-one matrix in $S$. Set

$$
Y=\ker y^t,\quad Z=\langle Ay,Ny\rangle,\quad P=Z^\perp=\langle x,p\rangle,
 \qquad X=xy^t,\quad X_p=py^t,\quad D=D_X,\quad T=D^{-1} D_{X_p}.
$$

Here $A,N$ span $S$, and $(x,y)$ is a general incidence point. The two diagonal matrices are invertible for a general ordered basis. Exchanging the slots $B,C$ and transposing the first matrix gives the opposite orientation, whose letters are primed. Choose independent $y,q$ spanning $\langle A^t x,N^t x\rangle^\perp$. Its radial tangent is $X_q=xq^t$.

Define

$$
\begin{split}
 F&=\{B: TV(B)=V(B_p)\text{ for some }B_p\},\\
 G^+&=\{C:T w(C)=w(C_p)\text{ for some }C_p\},\qquad
 G_0=G^+\cap (Z\otimes R^*),\\
 H&=\operatorname{rows} F,\qquad
 E=\operatorname{rows}\{[B\mid B_p]:B\in F\},\\
 \mathcal N&=\ker(WD)\cap\ker(WDT).
\end{split}
$$

Use $f,r,e,g,n$ for the dimensions of $F,H,E,G_0,\mathcal N$, respectively. The lifts are unique. Multiplication gives

$$
Y\supseteq\operatorname{im} B+\operatorname{im}B_p,\qquad
 p^t C=x^t C_p,\qquad C_p B^t=C B_p^t.                        \tag{1}
$$

For the first equation use $XB_p=X_p B$. For the last, commuting $T$ through $D_M$ gives membership of the difference in $S$. It vanishes on $y$, where $Ay,Ny$ are independent.

One consequence of generality used repeatedly is that $TV(B)=\mu V(B)$ forces $B=0$. For each possible support of a nonzero second evaluation choose in advance one physical input with exactly that support. If it is an eigenword support, its fixed representative $B_*$ satisfies $(p-\mu x)y^t B_*=0$, impossible for general $y$. This use of a finite list is valid even if the eigenvalue varies. In the same way a subspace obtained by requiring physical evaluations to have support in a fixed set depends only on that set. The families of general flags are irreducible by [Selection §4](selection.md), so the partition into equal diagonal values is constant after restriction to an open set.

## 2. Numerical bounds from the evaluations

Set $\delta=e-r$, $c=m-40+f$, $u=\dim G^+$. Then

$$
\begin{split}
 &0\le r\le4,\quad r\le e\le r+4,\quad f\le3r,\quad n\ge12,\\
 &g\le \min(2c,2(4-\delta),7),\\
 &u=n+32-m\ \le\ \min\{g+8-e,\ 4(4-\delta)-\max(0,r-\delta)\}. \tag{2}
\end{split}
$$

The physical space $V(Y\otimes R)$ of dimension twelve is contained in $\mathcal N$. The stacked maps $WD,WDT$ have rank $32-u$, giving the equality. The left and right sides of (1) give $(p^t C,-x^t C)\in E^\perp$, and this evaluation has kernel $G_0$. Also all rows of $C\in G^+$ lie in $J=\{h':(0,h')\in E\}^\perp$, of dimension $4-\delta$. For each $h\in H$ choose $h'$ with $(h,h')\in E$. Equation (1) forces $C_p h=C h'$. Prescribing $x^t C$ therefore prescribes $p^t C$ on $H$. The rank of restriction from $J$ to $H^*$ is at least $r-\delta$. This proves the vertical and paired-row inequalities. The two further bounds on $g$ are proved next.

## 3. Tangents and the opposite kernel

Apply [the rectangular appendix §2](../rectangles/rectangle-bounds.md) with four rows and columns to this incidence family. Write $U=Y\otimes R,\ U'=x^\perp\otimes R^*$,
$Q=\ker W/DV(U)$, of dimension $m-28$. The maps $f_s:U\to Q,\ g_s:U'\to Q^*$ there use $X_s=a_s y^t+x b_s^t$ and satisfy

$$
[g_t C,f_s B]-[g_s C,f_t B]
        =(a_s^t C)\cdot(b_t^t B)-(a_t^t C)\cdot(b_s^t B).       \tag{3}
$$

A vanishing $f_s B$ is equivalent to existence of a lift
$D^{-1}D_{X_s}V(B)=V(B_s)$, necessarily with $y^t B_s=b_s^t B$. The counterpart for $g_s C=0$ is a lift $D^{-1}D_{X_s}w(C)=w(C_s)$ with $x^t C_s=a_s^t C$. For the latter, the corrected representative in $\ker V^t$ defines zero precisely if $D^{-1}$ takes it into $\operatorname{im}w$, since that image annihilates $\ker W$ and has the complementary dimension. The row identity follows by applying $V^tD$.

In particular $F=\ker f_p,\ G_0=(Z\otimes R^*)\cap\ker g_p$. Let $D_*=(\operatorname{im} f_p)^\perp\subset Q^*$, of dimension $c=m-40+f\ge0$. For every $C\in G_0$, (3) with $p$ gives $g_s C\in D_*$. In the tangent space choose a complement of the radial direction $p$ containing $q$. It maps isomorphically to $Y^*$ via $s\mapsto b_s^t|_Y$, and two independent directions modulo $q$ give independent evaluations $d_s C=a_s^t C$ on $Z$ by the surjective differentials. Write $s$ also for the corresponding covector on $Y$. Define $L_s:D_*\to U^*$ by $L_s(\lambda)(B)=[\lambda,f_s B]$. Then

$$
L_s g_t C-L_t g_s C=t\otimes d_s C-s\otimes d_t C,\qquad
 L_s g_q C-L_q g_s C=q\otimes d_s C .                           \tag{4}
$$

The first equation for $s,t$ independent modulo $q$ distinguishes every $C\in G_0$, proving $g\le2c$.

Set $\rho=\operatorname{rank} g_q|_{G_0},\ \mathcal K=G_0\cap\ker g_q,\ \ell=\dim\mathcal K=g-\rho$,
$J_0=\{v:q\otimes v\in L_q(D_*)\},\ j=\dim J_0$.
Write $h$ for the rank of $L_q$ after reduction modulo $q\otimes R^*$. Then

$$
\mathcal K\subset Z\otimes J_0,\qquad
 \ell\le2j,\quad j+h\le c,\quad g\le h+2(c-\rho).               \tag{5}
$$

The second identity in (4) gives the inclusion. It also implies that modulo $q$ the images $L_s(g_q G_0)$ lie in the common projected image of $L_q$. The first identity still distinguishes all $C$ modulo $q$. The two copies of $D_*$ thus use at most $h+2(c-\rho)$ dimensions there.

Every $C\in\mathcal K$ belongs to the opposite $F'$, with mate $C_q$. Both have columns in $Z$, since (1) and $X_p^t C_q=X_q^t C_p$ give $x^t C_q=p^t C_q=0$. The paired copy of $\mathcal K$ lies in $Z\otimes E'$. If $\ell=2j,\ j+h=c$, then $\mathcal K=Z\otimes J_0$ and $L_q$ is injective. Every pure element $C=zv^t$ of that block has $C_q$ on the same column. Choose a tangent $s$ with $a_s\in z^\perp\setminus P$. The second equation in (4) gives $g_s C=0$. Then $X_s^t C_q=X_q^t C_s=0$, hence $a_s^t C_q=0$. Together with $x,p$ these tests prove the assertion.

### A projective test

Suppose no nonzero opposite input pair has both members supported on the same column line. Then

$$
g\le c\quad(\ell=0),\qquad
               \ell+h\le c-1,\quad 3g\le3c+\ell-1\quad(\ell>0). \tag{6}
$$

The first inequality follows at once from (5). For $\ell>0$, suppose $\ell+h\ge c$. In $\mathbb P(Z)\times\mathbb P(J_0)$ the locus $zv^t\in\mathcal K$ has dimension at least $\ell-j\ge c-j-h\ge0$ by intersecting the Segre variety with a linear subspace. Take two tangents $s_1,s_2$ with $a_{s_1},a_{s_2}$ independent modulo $P$. Put

$$
s(z)=(a_{s_2}^t z)s_1-(a_{s_1}^t z)s_2 .
$$

For a pure element on that locus $g_{s(z)}(zv^t)\in\ker L_q$, by (4). Its $c-j-h$ coordinate equations of bidegree $(2,1)$ have a simultaneous zero on the locus, by projective dimension after the embedding of that bidegree. As before, the additional test $a_{s(z)}\in z^\perp\setminus P$ forces the opposite lift to preserve the column, a contradiction. This proves the middle bound. Substitute $\rho=g-\ell$ and $h\le c-\ell-1$ in (5) for the last.

## 4. The upper bound of seven on $g$

We first record two facts about $Z$. It contains no fixed line at general $y$, since the two anchor maps modulo that line would be pointwise dependent with joint image of dimension at least two, forcing an anchor combination of rank at most one. Here we use the elementary two-map criterion from the rectangular appendix §4.1. When the column support is full, a fixed plane $D_0$ meeting general $Z$ must be the image of a rank-two pencil member, by the same criterion modulo $D_0$. There are at most two such members up to scale. If the pencil has an invertible member, each gives at least a double root of the determinant quartic. Otherwise three distinct drops from rank three would make all cubic three-minors proportional. The general three-dimensional image would be fixed by its Plücker coordinates, contrary to full support.

Assume $g=8$. With $y$ fixed, move $x$ to $x+tp$. For every $C\in Z\otimes R^*$ the vectors
$(1+tT)^{-1}T w(C)$ lie in $\operatorname{im}w$ for general $t$. Expanding modulo that image gives $T^j w(C)\in\operatorname{im}w$ for every $j\ge0$. Group the active labels by common diagonal value $\mu$ and let $\mathcal C_I$ be the space of tests with words supported on group $I$. Spectral projections are polynomials in $T$, so the direct sum of these spaces contains $Z\otimes R^*$. The spaces are fixed as the flag varies on a general open set. Thus their sum contains $H_A\otimes R^*$ where $H_A=\operatorname{im}A+\operatorname{im}N$. Put $d_I=\dim\mathcal C_I$, and write $b_I$ for its total column dimension. By (1) its columns annihilate $p-\mu x$.

In full column support this gives $b_I\le2$, since otherwise the moving $P$ contains a fixed line. A plane of columns must meet $Z$, so occurs at most twice in total, by the preceding facts and the uniqueness of the line of $p-\mu x$ in $P$ annihilating that plane. If $b_I=1$, the tests have form $u v^t$ for $v$ in a $d_I$-space. Since $M^t u$ varies freely on $L$, these require at least $4d_I$ labels. If $b_I=2$, the restriction of $M^t$ to that plane loses at most one dimension, since $S$ has a member of rank at least three. Complete the first restriction and the tests to the full inner-two product. Any missing dimension admits a rank-one representative in a successive extension, at cost at most four products. Thus

$$
|I|\ge 26-4(1+8-d_I)=4d_I-10 .
$$

The total is at least $4\cdot16-20>40$.

For three-dimensional column support choose $p$ on its fixed annihilator line. This is an affine change with nonzero slope in $T$, preserving its partition and all the spectral projections. The zero group $I_0$ consists precisely of the active first coefficients annihilated on the left by $p$. Its tests are in $H_A\otimes R^*$. For nonzero groups the fixed annihilator of the columns contains $p-\mu x$, so modulo $p$ it contains the general direction of $x$. Hence $b_I\le1$. For nonempty test spaces in these groups write $\mathcal C_I=u_I\otimes J_I$. Then $p^t u_I\ne0$, since otherwise $x^t u_I=0$ at general $x$.

Set $s=\sum_{I\ne I_0}d_I$ and $b=\dim\sum J_I$. On the sum of all test spaces, evaluation by $p^t$ has image of dimension $b$ and kernel exactly $H_A\otimes R^*$. Thus $d_{I_0}=12-(s-b)$. At $M=p a^t$ with $a$ arbitrary, only nonzero groups contribute, and $M^t C$ together spans sixteen dimensions. In each such group the second coefficients span at least the entire block $K^*\otimes J_I$, by varying $M\in L$ in that test space. On quotienting out $K^*\otimes\sum J_I$ the groups must still supply $16-4b$ dimensions. The nonzero groups therefore need at least $4(s-b)+16$ labels. Put all inactive labels into the zero group. On its $d_{I_0}$-space of tests this enlarged group computes the product for unrestricted first matrices. Completing the tests to $H_A\otimes R^*$ costs at most $4(s-b)$. By the full inner-three bound 31, the enlarged group needs at least $31-4(s-b)$ labels. The total is at least 47, a contradiction.

This completes (2) in both orientations. At $m\le38$ in particular $c\ge0$ gives $f\ge2$.

# Bounding the test space by a binary determinant

Work in the full orientation and with the original eligible pencil of [Large row graphs](graphs.md). We prove

$$
j=4-(e-r),\quad b=4-r,\quad f\le6
       \quad\Longrightarrow\quad g\le j+2b .
$$

If $j>0$, equality requires both $f=6$ and $j+b\le3$. In particular for $r=e=3,\ f=6$ one has $g\le5$.

## 1. Column-preserving tests

Write $w(C)$ for the active test word and use [the radial notation](radial.md). Consider

$$
C=z\otimes v\in G_0\setminus0,\qquad C_p=z\otimes v',
                             \qquad z\in Z .
$$

The two rows $v,v'$ are independent. Indeed, proportionality gives a word supported on one spectral group. The total column space of the group's tests is fixed, contains $z$, and has dimension at most two. The general $Z$ contains no fixed line. Thus the column space is a plane $D$, and $z$ moves densely on its projective line. The group supports at most two test dimensions by [Large row graphs §1](graphs.md). Two distinct columns already give independent tests, and a third forces their rows to be proportional. The group then supports $D\otimes v$, excluded there as well.

Set $k=D_X^{-1}w(C)$. For every $M\in L_z^t=\{M\in L:M^t z=0\}$, a ten-space, $D_M k$ belongs to the common kernel

$$
\mathcal N^*=\ker(V^tD_X)\cap\ker(V^tD_{X_p}).
$$

Indeed decoding gives $M^t C=M^t C_p=0$. The kernel has dimension $38-32+f=6+f$ by stacking the two evaluations. It contains $w(Z\otimes R^*)$ of dimension eight. Therefore on a subspace $\mathcal P\subset L_z^t$ of dimension at least $12-f$ we have

$$
D_M k=w(z\otimes h_M+z_1\otimes t_M),\qquad
 (N^t z_1)\otimes t_M=(M^t z_1)\otimes t_N
                                 \quad (M,N\in\mathcal P),       \tag{1}
$$

where $z,z_1$ span $Z$. The last identity follows by commuting the two diagonal matrices and decoding.

For the given support $I=\operatorname{supp}k$, let $U$ be the space of tests supported on $I$ and $D$ the span of their columns, now allowing several spectral groups. Put $N_I=\{M\in L:a(M)|_I=0\}$. If $D$ is the full four-space then $N_I=0$, since the identity gives $M^tD=0$ there. Thus $D_M k$ detects every $M\in L$. If some $N^t z_1\ne0$ on $\mathcal P$, impose one scalar equation on $M^t z_1$ using a component nonzero for $N$. Equation (1) gives $t_M=0$ on at least five dimensions, contrary to injectivity into the four-space of $h_M$. Hence $\mathcal P\subset X_Z$ in the notation of [Two physical multipliers](intrinsic.md). As $\dim X_Z=6$, we must have $f=6,\ \mathcal P=X_Z,\ k\in\mathcal C_Z$. This accounts for at most one dimension of such pairs altogether.

## 2. Proper column support

Let $D$ be proper, with $d=\dim D$. At a general flag $D\cap Z$ is exactly the line of $z$, since $D$ is on a finite fixed list. Also $d\ge2$ and at least two distinct lines $z$ occur for each support under consideration, as in [the injectivity proof](intrinsic.md). Write

$$
s=\dim\{v:z\otimes v\in U\}\ge2,\qquad t=\dim N_I.
$$

All the tests in (1) lie in $U$ and hence have columns on $z$. This gives

$$
t\ge12-f-s\ge6-s.                   \tag{2}
$$

The two support counts in [Column-preserving input pairs §2](pure.md) apply after transposing the first matrix. To spell out the correspondence, the first set of original labels is $I$ together with the two anchors. Its joint first kernel is $N_I$ because the anchors span the pencil. Its complementary set has joint test kernel $U$. The two independent columns carrying $s$ rows are available by choosing two general flags on the same support stratum. The hyperplane case $d=3$ in those counts requires only $t\ge6-s$, and so is excluded. The two-plane case requires $t\ge7-s$, and uses that at $d=2$ the lines carrying $s$ rows vary densely in $\mathbb P D$, true here since $Z$ contains no fixed line. Thus $d=2,\ t=6-s,\ f=6$. Such a $D$ must be one of the at most two rank-two pencil images by [Radial evaluations §4](radial.md).

At most one independent pair can occur on a given line $z$ in this case. Suppose two occur and take a general combination so that $I$ contains both supports. If its column space is now full, the preceding intrinsic argument for the general combinations has already given a contradiction. Otherwise $d=2,\ t=6-s$ for this joint support. Let $B_z$ be the two-space of initial rows, and $E_z=a_I(L_z^t)\subset\mathbb C^I$. For a general $v\in B_z$, multiplication by $k(v)=D_X^{-1}w(z\otimes v)$ carries $E_z$ onto $\mathcal N^*\cap\mathbb C^I$. Indeed its image lies there, and

$$
\dim E_z=10-t=4+s,\qquad
       \dim(\mathcal N^*\cap\mathbb C^I)\le(6+f-8)+s=4+s .
$$

Here $N_I\subset L_z^t$, and the physical eight-space intersects this coordinate subspace precisely on the $s$ supported rows.

Taking ratios at two general independent rows shows that $E_z$ is invariant under coordinate projection onto each class of indices with proportional functionals on $z\otimes B_z$. The ratio diagonal has exactly these classes, so the projections are polynomials in it. Pass to a general stratum with these classes fixed and choose another flag with line $z'\ne z$. The same projections preserve $E_{z'}$. Every $M\in L_{z'}^t$ is then a sum of matrices in that space whose first reads on $I$ occur in just one class, up to a member of $N_I$. For each such summand $M_j$, evaluation against $z\otimes B_z$ at the original flag gives an output depending on at most one scalar of $v$, since the test reads outside $I$ vanish. The true map $v\mapsto (M_j^t z)\otimes v$ has rank two unless $M_j^t z=0$. This proves $L_{z'}^t\subset L_z^t$, impossible since both have dimension ten and their intersection has dimension at most eight.

## 3. First-order variation of a column

Suppose there were a solution with $z=z_0+\epsilon z_1$, $z_0,z_1$ a basis of $Z$, over $\mathbb C[\epsilon]/(\epsilon^2)$, with nonzero constant test. Necessarily $f=6$. Write $k=k_0+\epsilon k_1$. The union of their supports detects every $M\in L$, because the tests giving the constant and linear coefficients of $D_X k$ together have columns spanning $Z$, which is contained in no fixed proper support. Consequently

$$
D_{M_0+\epsilon M_1} k=0\quad\Longrightarrow\quad M_0=0 .
$$

Indeed first use the constant coefficient on the support of $k_0$, then the linear coefficient on that of $k_1$ outside it.

The ten-space $L_z^t$ is still free of rank ten because the evaluation matrix at $z_0$ has a unit four-minor. The four equations modulo the physical eight-space leave a free rank-six direct summand $\mathcal P$ on which (1) holds. A system of $b$ equations on a free module of rank $a$ over this ring always leaves at least $a-b$ free parameters, by pivoting on units and then on entries proportional to $\epsilon$. If any $N^t z_1$ on $\mathcal P$ has a unit component, the previous scalar restriction and (1) give a free rank-five summand with $t_M=0$. Four further equations on $h_M$ would kill the diagonal evaluation at a vector with nonzero reduction, impossible. Thus $\mathcal P$ reduces onto $X_Z$ by dimension, and $k_0\in\mathcal C_Z$.

By [injectivity in (1) of Two physical multipliers](intrinsic.md), the reduced map has rank six. Its $t_M$-component has rank at least two on reduction. Use two parameters giving independent reduced rows. A unit minor provides linear functionals distinguishing their rows over the ring. The exchange in (1) shows $M^t z_1=0$ for both parameters, then for all of $\mathcal P$. Hence $\mathcal P$ equals the scalar extension of $X_Z$, by reduction of a basis. Now $k_0,k_1\in\mathcal C_Z$ are independent, as is seen from their $X$-evaluations. This contradicts the one-dimensional bound there.

## 4. The determinant

Let $J$ be the annihilator of the vertical rows in $E$, of dimension $j$. For $C=z\otimes v\in Z\otimes J$, the condition $C\in G_0$ gives $2j-g$ equations linear on $v$ with coefficients linear on $z$. Its mate $C_p$ already has $C_p h\in\langle z\rangle$ for $h\in H$ by radial exchange. For each of $b$ complementary row arguments $h$, extend $C\mapsto C_p h$ linearly from $G_0$ to $Z\otimes J$, with values in $x^\perp$. These extensions exist since $x^t C_p=p^t C=0$. In coordinates of $x^\perp$ with $z=(s,t,0)$, require the extended vector $(d_1,d_2,d_3)$ to satisfy $d_3=0,\ s d_2-t d_1=0$. This contributes one linear and one quadratic coefficient row on $z$ per argument.

There are $2j-g+2b$ equations on $j$ coordinates. Fewer than $j$ would give pairs for all lines, whereas §§1–2 permit at most three lines. At equality with $j>0$ the determinant is a nonzero binary form of degree $j+b$. It has only simple roots. Indeed the kernel dimension at a root is one by §§1–2, and pivoting on a unit $(j-1)$-minor at a multiple root would give the first-order solution forbidden in §3. The equations express column containment also in the first-order ring, since one of $s,t$ is a unit in either chart. These roots require $f=6$ and $j+b\le3$, as asserted.

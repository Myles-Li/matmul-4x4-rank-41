# Comparing two radial parameters

Work with the [radial notation](radial.md), an original eligible pencil and 38 active labels, as in [Large row graphs](graphs.md). We show

$$
\text{full column support and } n\ge16
    \quad\Longrightarrow\quad (f,r,e,g,n)=(6,3,3,5,16).
\tag{1}
$$


## 1. A complete input block

In either orientation, $f=3r$ with $r\ge2$ is impossible. Otherwise $F=Y\otimes H$. Holding $y$ fixed and replacing $x$ by $x+t p$ gives

$$
F_t=Y\otimes H_t=\{B+t B_p:B\in F\}
$$

for general $t$, by the corresponding change of the radial diagonal to $(1+tT)^{-1}T$ and equality of the dimensions. The intersection of the general $H_t$'s is zero. Otherwise for a fixed nonzero $B_*$ in all these blocks, $(1+tT)^{-1}V(B_*)$ lies in $\operatorname{im}V$ for general $t$. Expansion gives a nonzero invariant subspace there, contradicting input eigenword avoidance.

Write the row lift $B\mapsto B_p$ on the initial block as a three-by-three matrix of maps $H\to R$ in a basis of $Y$. Every off-diagonal map and every difference of diagonal maps takes values in $H_t$ for general $t$, hence vanishes. There is a single row lift $L_1$, with $L_1-\mu\operatorname{incl}$ injective at every $\mu$. For each active second coefficient $V_i$, written in coordinates with $V_i(z\otimes h)=z^t V_i h$, we have

$$
V_i (L_1-\mu_i\operatorname{incl})H
                         \subset\langle y\rangle,\qquad \mu_i=T_{ii}.
$$

Modulo $y$, the map $V_i$ has rank at most $4-r\le2$. This rank is $\min(3,\operatorname{rank}V_i)$ by generality, so general $y$ misses its fixed image. The left side vanishes. We would therefore have $T V(z\otimes h)=V(z\otimes L_1 h)$ for every $z\in K$. Choosing $y^t z=1$ and decoding gives $p\otimes h=x\otimes L_1h$, impossible for nonzero $h$.

## 2. Numerical reduction

First, in **either** orientation $n\ge16$ implies $f\le6$. Suppose otherwise, so $r\ge3,\ u=n-6\ge10$. Use (2) of [Radial evaluations](radial.md). At $r=4$ the vertical inequality implies $e=4$, excluded by [Large row graphs §3](graphs.md). At $r=3$ either $e=4,\ u=10,\ g=6$, violating §5 there, or $e=3$, so $f\le2e$ at $n=16$ by [Column-preserving input pairs §3](pure.md). The latter case at $n\ge17$ is excluded by [Large row graphs §2](graphs.md).

Now let the orientation be full and $n\ge16$. Sections 3–5 of [Large row graphs](graphs.md) give $e\le3$, except possibly at $r\le2,\ e\ge4$, which is impossible by the vertical inequality. We have $e\ge2$, since $e=1$ would give $f\le3$ and $3\le e+n-14\le g\le2(f-2)$. Thus

$$
4\le e+n-14\le g\le2(f-2).
$$

For $f=6$, §1 gives $r=e=3$, and [the binary determinant](test-pairs.md) gives $g\le5$, forcing the tuple in (1). For $f=4,5$ only

$$
(f,g)=(4,4),(5,5),(5,6)             \tag{2}
$$

are possible. Indeed $g=4,\ f=5$ would require $r=e=2,\ n=16$, contradicting $f\le2e$.

## 3. Opposite inputs on an entire column line

We exclude (2) at once. In each case $g>c=f-2$ with $c\le3$, so the projective test (6) of [Radial evaluations](radial.md) gives a column-preserving input pair in the opposite orientation. Thus $n'\ge16$ by [the input-pair bound](pure.md), and $f'\le6$ by §2. The integer inequalities (5) of [Radial evaluations](radial.md) give exactly the following options before any further restrictions.

| $(f,g)$ | $(\rho,\ell,h,j)$ |
| --- | --- |
| $(4,4)$ | $(0,4,0,2)$ |
| $(5,5)$ | $(0,5,0,3),(1,4,1,2)$ |
| $(5,6)$ | $(0,6,0,3)$ |

In particular $j+h=c$, so $L_q$ is injective. The subspace $\mathcal K=G_0\cap\ker g_q$ has dimension $\ell$ in $Z\otimes J_0$, $\dim J_0=j$. For every nonzero $z\in Z$ it contains at least two independent $z\otimes v$, since $\ell-j\ge2$.

For each such $C=z\otimes v$, any tangent $X_s=a_s y^t+x b_s^t$ with $a_s^t z=0$ has $g_s C=0$. Indeed (4) of [Radial evaluations](radial.md) gives $L_q g_s C=0$ for the chosen tangent complement. Adding radial directions preserves vanishing since $C\in G_0$. Thus for $k=D_X^{-1}w(C)$ we have

$$
D_{X_s} k=w(C_s),\qquad x^t C_s=0 .
\tag{3}
$$

Moreover $C_q$ also has its columns on $z$. It has columns in $Z$ by radial commutation, and a tangent with $a_s\in z^\perp\setminus P$ gives $X_s^t C_q=X_q^t C_s=0$.

Fix a general $x$ and write $R_x=\langle A^t x,N^t x\rangle^\perp$. The normalized opposite input space

$$
\mathcal F'=\{k:D_{x b^t}k\in\operatorname{im}w
                                  \ \text{for every }b\in R_x\}
$$

has dimension $f'$ and is independent of the choice of basis of $R_x$. Its elements give pairs of matrices, one for each basis vector, with columns in $x^\perp$. Evaluation on either of two general basis vectors is injective. For general $y\in R_x$, let $\mathcal K_y\subset\mathcal F'$ be the normalized $\ell$-space just obtained, with evaluations on both basis vectors supported in the plane $Z_y=\langle Ay,Ny\rangle$. If the member comes from a pure $C$ on $z$, the two evaluations are on that same column.

## 4. Moving planes

Suppose $Z_y$ varies. For independent general $y_1,y_2\in R_x$ these two planes meet on a line $z$. Their word spaces intersect in dimension at least $2\ell-f'$. All evaluations of these common words are on $z$. Such a space has dimension at most three. Indeed if it had dimension four, its first evaluation would fill $z\otimes R^*$ and the second would be an endomorphism of this same four-space, contrary to opposite input eigenword avoidance. Thus $\ell=4$ and $j=2$.

Evaluate both word spaces at $y_1$. The first space gives a whole block $Z_{y_1}\otimes J_1$ with $\dim J_1=2$. The second also gives a block $Z_{y_2}\otimes J_2$ with $\dim J_2=2$. Indeed at $y_2$ it is a whole block, and transfer to $y_1$ is injective and preserves each pure column. Such a map acts by one row map on this block, by comparison at two basis columns and their sum. The intersection has dimension at least $8-f'\ge2$, forcing $J_1=J_2$. Their sum is $x^\perp\otimes J_1$ of dimension six, equal to the whole opposite input space at $y_1$. This contradicts §1.

## 5. A plane constant along the parameter line

Suppose instead $Z_y=Z$ throughout general $y\in R_x$. Pick general $z\in Z$. At both $y_1,y_2$ the pure subspaces of §3 at $z$ have dimension at least two in the same space of normalized words whose evaluations are all on $z$. This space has dimension at most three by the same eigenword argument. Hence a nonzero $k$ occurs at both parameters.

For $i=1,2$, take the matrices

$$
M_i=a_i y_i^t+x b_i^t\in L,\qquad a_i\in z^\perp .
$$

Every such $a_i$ is possible, since $A^t x,N^t x$ are independent. The differentiated incidence equations are precisely the condition $M_i\in L$. Thus (3) gives $D_{M_i} k=w(C_i)$ with $x^t C_i=0$. Commuting the diagonals and decoding now gives

$$
y_2 a_2^t C_1=y_1 a_1^t C_2 .
$$

Independence of $y_1,y_2$ and free choice of $a_1,a_2$ imply both $C_i$ have columns on $z$. These first matrices together span six dimensions. Modulo $x\otimes K^*$ each parameter contributes two new dimensions, and $x\otimes R_x$ contributes two more.

But $M\mapsto D_M k$ detects every first matrix on $L$. Indeed the tests on its support have total column space containing $z$, and a general $z\in Z$ avoids every proper fixed space on the finite list of possibilities, by full column support. A vanishing evaluation would therefore kill the entire four-space by transpose. The six dimensions cannot inject into $w(z\otimes R^*)$, a four-space. This proves (1).

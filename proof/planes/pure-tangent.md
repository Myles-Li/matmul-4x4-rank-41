# The tangent family of a pure point in the five-row system

Work under (1) of [the hyperplane calculation](hyperplane-correction.md). Use its conclusion (4) and §5. Write

$$
\mathcal T=\{(C,t_C): C\in H^\perp\subset\operatorname{Sym}^2 K\},
$$

where $H$ is a nonzero symmetric bilinear form on $K$. Suppose there is a tensor $T_z=(z^2,0)$ with $z\ne0$, after choosing the fifth coordinate. We use the pure case, i.e. $R_z$ vanishes on $L_z=\{M\in L:Mz=0\}$. Choose a splitting $K=\langle z\rangle\oplus K'$. With $M\in L_z$ we view $M$ as a matrix on $K'$ and use $L_z$ of dimension ten. It is cut out by the two-dimensional space $\bar S$ of anchor restrictions. We choose the gauge in (1) of the hyperplane calculation so that $R_z=0$ on $L$. Put $r=R_{e_5}$ for the fifth row.

Let $I_0$ be the set of all active labels with $a_i(M)=c_i(Mz)$ on $L$, and let $u$ be the nonzero word of $T_z$. Then

$$
F(a,z)_i=u_i c_i(a)\quad (i\in I_0),
  \qquad F(a,z)_i=0\quad (i\notin I_0).
$$

The support of $u$ is contained in $I_0$ and has at least four distinct projective $c_i$'s spanning dimension at least three. The number of remaining labels on $L_z$ is thus

$$
m=38-|I_0|\le34 .
$$


## 1. The linear coefficient is injective

Use $z\odot v=zv^t+vz^t$. For $v$ in $P=\{v\in K': H(z,v)=0\}$, put $T v=t_{z\odot v}\bmod z\in K'$. Then $T$ is injective.

Indeed if $T v=0$ we may replace $t_C$ by $t_C-Cd$ with $d(z)=0$ to set $t_{z\odot v}=0$ as well. Equivalently absorb the multiple of $z$ in $t_{z\odot v}$ into the following row $r_v$. The first word for the corresponding $\lambda_v$ on $L_z$ is

$$
D_M\lambda_v=V(z\otimes r_v(M))+F(Mv,z).
$$

Outside $I_0$, every second read detecting $z\otimes r_v(L_z)$ has its first restriction to $L_z$ in the span of the components of $r_v$. Inside $I_0$ the restrictions are zero. Thus the [physical row inequality](../pencil/rows.md) implies that $r_v|_{L_z}$ has rank at most one. For $i$ in the support of $u$, evaluation at $i$ now puts every $c_i\otimes v$ in $\bar S$ plus a single line. If $v\ne0$, the three-dimensional lower bound on the span of the $c_i$'s forces that whole three-space to lie in $O^*\otimes v$. This is impossible because $\bar S$ contains an element of rank at least two, by restricting an anchor combination of rank at least three.

Consequently the point is reduced in the locus $H(k,k)=0,\ t_{k^2}\parallel k$, the kernel of $T$ being precisely its tangent space in projective $K$.

## 2. The complementary three-dimensional direction space

Suppose $P$ has dimension two. Choose a nonzero linear form $\ell\in(K')^*$ cutting out $T(P)$. We obtain a family of words $\lambda(k)$, homogeneous cubics in $k\in K'$, a scalar quadratic $g$, and a vector cubic $w$ with

$$
C(k)=\ell(k) k^2+z\odot w(k),\qquad
    H(C(k))=0,\qquad t_{C(k)}=g(k)k\bmod z.
$$

Indeed choose $w_0(k)$ quadratic so that $C_0=k^2+z\odot w_0$ is in $H^\perp$. Take $g=\ell(t_{C_0}\bmod z)$. Then $g k-\ell(k)(t_{C_0}\bmod z)$ lies in $T(P)$. Add to $\ell(k)w_0$ its inverse image under $T$, obtaining $w(k)$. Take $\lambda(k)$ to be the word of $C(k)$. Here $\odot$ and the contraction with $H$ use the same convention as in §1.

On $L_z$ the simultaneous word identity becomes

$$
\tfrac12 WD_M^2\lambda(k)=(M k)\otimes r_k(M)
                            +\tfrac{\ell(k)}2\psi(M k,M k),\qquad
         r_k=\ell(k)R_k+g(k)r .                                     \tag{1}
$$

All $I_0$ have disappeared from these quadratic equations. At a general $k$, let $X_k=\{M\in L_z:Mk=0\}$. It has dimension six. Indeed a failure of surjectivity onto $O$ would require $\bar S$ to contain a product with second factor $k$. This is ruled out for general $k$ by any nonzero two-minor on $\bar S$.

In fact

$$
s=\operatorname{rank}(r_k|_{X_k})\le3 .            \tag{2}
$$

On $X_k$, differentiating (1) with respect to $k$ in every direction $u$ yields the products of all entries of $M u$ with all entries of $r_k(M)$. These span $6s-\binom{s}{2}$ quadratic dimensions on the six-space. The first reads on $X_k$ separate points, so the restrictions of their squares to the kernel of $r_k|_{X_k}$ add at least $6-s$ dimensions. Further, (1) vanishes on $X_k$, and its mixed terms with $L_z/X_k$ contribute another $4s$ dimensions. Thus

$$
m\ge 6s-\binom{s}{2}+6-s+4s .
$$

At $s=4$ this is 36, proving (2). At $s=3$ the right side is 30. One may replace $6-s$ by the actual squared-read rank on the corresponding kernel. Further, if $v\in J^*$ kills $r_k(X_k)$, then $r_k(M)v=d_v(Mk)$ on $L_z$, and the scalar coordinates of

$$
(M k)d_v(M k)+\tfrac{\ell(k)}2\psi_v(M k,M k)
$$

add their full rank to this lower bound, as they vanish even on the mixed terms.

If $s>0$, the map $M\mapsto D_M\lambda(k)$ is injective on $X_k$ at general $k$. On that six-space, outside $I_0$, it is the restriction of the evaluation of $k\otimes r_k(M)+z\otimes r'(M)$ for some row $r'$, by the first word identity and the support of $F(-,z)$. 
For every possible support $I$ of a word, take the fixed space of all physical inputs with active reads supported on $I\cup I_0$. For the support $I$ at hand the columns of this space span $k$ modulo $z$, since $s>0$. By generality of $k$ they must span all of $K'$ modulo $z$. Any $M\in L_z$ with $D_M\lambda(k)=0$ kills them all, proving the assertion.

## 3. The case $H(z,-)=0$

Here $P=K'$ and $T$ is invertible. Put $n=10$, $\rho=\operatorname{rank}(r|_{L_z})$, and let $\mu(k)$ be the linear family of words for $z\odot T^{-1}k$. The square equations on $L_z$ reduce to

$$
\tfrac12WD_M^2\mu(k)=(M k)\otimes r(M).
                                                                    \tag{3}
$$

They contain the whole product of $L_z^*$ with the $\rho$-space of components of $r|_{L_z}$, and the restrictions of the squared reads to $\ker r|_{L_z}$ supply $10-\rho$ more dimensions. Thus

$$
34\ge m\ge10\rho-\binom{\rho}{2}+10-\rho .
$$

This excludes $\rho=4$. For $\rho=3$ equality holds, so all $m=34$ squared reads are independent. The support of the linear family on the remaining labels contains at least 27 indices by the product dimension. Every output there has rows in $r(L_z)$ by (3), using independence. Thus with a nonzero test column killing that three-space, no more than seven labels can contribute on $L_z$, contradicting the first-input flattening rank ten of $M\mapsto (x\mapsto Mx)$.

Let $B_0=\ker(r|_{L_z})$. The products of first reads on $B_0$ with components of $\mu(k)$ span at most eight dimensions. Indeed outside $I_0$ their joint values belong to the restriction of $V(z\otimes J)+F(O,e_5)$ by the first word, and on $I_0$ they vanish. If $\rho>0$ and $k$ is general, the map $M\mapsto D_M\mu(k)$ is injective on $B_0$. For a member of the kernel, all first reads on the fixed support of the family vanish. Thus its product with every $\mu(k')$ is zero. Mixed polarization of (3) against arbitrary $N\in L_z$ gives $(M k')\otimes r(N)=0$ for all $k'$, forcing $M=0$. Hence $10-\rho\le8$, so $\rho=1$ is impossible.

If $\rho=0$, the restricted $V(z\otimes J)+F(O,e_5)$ consists entirely of relations on the $m$ labels of $L_z$, by (1) of the hyperplane calculation. Consequently its dimension is at most $m-28\le6$, by eliminating that many independent products and applying the [ten-space cost](../pencil/rows.md) §1. Thus the common kernel

$$
B=\{M\in L_z:D_M\mu(k)=0\text{ for all }k\}
$$

has dimension at least four. Indeed a general $k$ detects every visible label. Write $r(N)=h_5(Nz)$ on $L$, where $h_5\ne0$ by radial injectivity. Polarize the full square identity of $z\odot v$, taking $M\in B,\ N\in L$. With $a=Nz$ arbitrary this gives

$$
\psi(a,Mv)=-(M T v)\otimes h_5(a)-a\otimes R'_v(M).
                                                                    \tag{4}
$$


Here $R'_v$ absorbs the $z$-component of $t_{z\odot v}$, which in fact contributes zero on $B$ since $r|_B=0$. The two coefficients on the right are determined linearly by $Mv$. For if a sum $w\otimes h_5(a)+a\otimes h$ is zero for every $a$, take $a$ independent of $w$ with $h_5(a)\ne0$ to see that both coefficients vanish. Therefore $Mv\mapsto MTv$ defines an endomorphism on the total image $U_B$ of $B$, since $P=K'$. We have $\dim U_B\ge2$ because an image line permits only three dimensions of matrices. Choose an invariant plane $U\subset U_B$ by triangularization. Now (4) allows a gauge of $\psi$ for which $\psi(O,U)\subset U\otimes J$, by extending the linear rule $Mv\mapsto R'_v(M)$ from $U$. This contradicts §4 of the hyperplane calculation.

We are left here with $\rho=2$, in which the eight-dimensional space $B_0$ maps onto all the restricted words $V(z\otimes J)+F(O,e_5)$ upon multiplication by a general $\mu(k)$.

# The two small square sizes at twelve simultaneous dimensions

Use the full forward orientation of an eligible pencil spanned by two original reads in a complex forty-term formula. At $n=12$ the cases $f=e=t$ with $2\le t\le3$ are impossible. We use [the general-plane test](../pencil/planes38.md), [the simultaneous system](../core/universal-system.md), [the zero-correction bound](zero-rows.md) and [the symmetric seven-space obstruction](seven.md). We explain how the simultaneous construction applies at both sizes. The rank-four reduction is separate.

## 1. The simultaneous spaces

At a general $y$, $Y=\ker y$, the actual words $U_y$ and their paired rows have dimension $t$. The maps $A_b$ by contraction of the radial physical pairs with $b\in K^*$ are invertible at general $b$ by the general-plane test. Their common kernel is zero. Identify the paired rows with the coefficient space $E_y\subset\operatorname{Hom}(O,\mathbb C^{38}/V)$ by

$$
(A_b\lambda)(a)=[D_M\lambda]\quad(M|_Y=a b|_Y).
$$

Here $V$ in the quotient denotes the image of second evaluation. For clarity, lifts $M\in L$ exist since the two anchor values at $y$ are independent. The identification is well defined by simultaneous decoding at a radial basis $xy,py$. The two outputs are $a\otimes b B_x,a\otimes b B_p$, and their joint kernel is $V(Y\otimes J)$ by $n=12$. A zero quotient class would give a pair of outputs $(x\otimes h,p\otimes h)$, impossible for the displayed outputs when $a\ne0$ unless both vanish. Thus no nonzero paired row gives a zero coefficient.

Let $\mathcal S=\sum E_y,\ s=\dim\mathcal S$, and let $\mathcal T\subset K\otimes\mathcal S$ be spanned by the local tensors $T_{\lambda,y}\in Y\otimes E_y$ with $bT_{\lambda,y}=A_b\lambda$. We use the local lifts, their uniqueness and the word identities of §§1–3 of the simultaneous system. Those arguments only require the invertible general contraction, the full forward pencil and radial spanning. In particular distinct general local word spaces are disjoint. Indeed if $\lambda\in U_y\cap U_z$ for general $y,z$, take any nonzero $a$ with $az\in L$. Then $(A_z\lambda)(a)=[D_{az}\lambda]=0$, so $A_z\lambda=0$, hence $\lambda=0$.

We thus have the maps $F,R,p,\pi$ and equations (1), (3), (4) of the simultaneous system, including

$$
[D_M\pi(T)]=\sum_i s_i(Mk_i),\qquad
     D_M\pi(T)=V(TR(M))+\sum_i F(Mk_i,s_i)
$$

for $T=\sum_i k_i\otimes s_i$. The tensor $TR(M)$ denotes $\sum_i k_i\otimes R_{s_i}(M)$. On $E_y$ the rows $R_s(xy)$ recover the radial identification.

## 2. Counting the symmetric projections

Contraction $y:\mathcal T\to\mathcal S$ is onto generally. Indeed a finite collection of general $E_z$'s spans $\mathcal S$, and contracting the corresponding local tensors by a general $y$ gives all these spaces. The drop locus contains no divisor. For any fixed irreducible divisor in $\mathbb P K^*$, and general $z$, the nonzero determinant of contraction on the local space at $z$ cannot vanish identically on that divisor. Its factors depend only on the variable modulo $z$, by polynomial degree in the direction $z$. A fixed nonconstant equation cannot have zero directional derivative in general directions. Taking finitely many such $z$'s proves the claim.

The contraction kernel is exactly the local copy of $U_y$ at a general point. It contains this copy and maps under $\pi$ into $U_y$. If $yT=0$ and $\pi(T)=0$, then the map on first matrices defined by $\sum_i s_i(Mk_i)$ vanishes on $L$. It is thus a combination of the anchor equations with fixed vector coefficients. On all $M=xy$ it also vanishes, forcing those coefficients to be zero by independence of the anchor values at $y$. Hence $T=0$, proving $\dim\mathcal T=s+t$.

On a general projective line of $y$'s, the kernels span $\mathcal T$. Indeed the contractions give a surjective bundle map from the trivial $\mathcal T$-bundle to $\mathcal S\otimes\mathcal O(1)$. Any constant functional killing the kernels would give a global section of $\mathcal S^*\otimes\mathcal O(-1)$, which is zero. Using only the general points gives the same span by continuity. Contracting by a fixed general $b$ shows that the $E_y$'s along this line span $\mathcal S$.

Define

$$
\mathcal P=\{q:\mathcal S\to K\text{ linear}:yq|_{E_y}=0
                    \text{ for general }y\}.
$$

For general $y$, evaluation $q\mapsto yq$ is injective. A linear section vanishing at $y$ is a scalar linear form times a constant functional along a general line through $y$, and the functional must vanish by the preceding span argument. For $a\in E_y^\perp$ and any $z\in K^*$, the functional $a(zT)$ kills $\ker(y\,\cdot\,)$, hence equals $b_z(yT)$ for a unique $b_z$ linear in $z$. As $y\ker(z\,\cdot\,)=E_z$ for general $z$, $b_z$ annihilates $E_z$ and so defines $q\in\mathcal P$. Taking $z=y$ gives $yq=a$. This proves

$$
\dim\mathcal P=s-t,\qquad
                  (zq)(yT)=(yq)(zT)\quad(q\in\mathcal P).
$$


## 3. The size of the common kernel

Let $G=\mathcal P^*$ and $P:\mathcal S\to K\otimes G$ collect the projections. Then $E_y=\ker(yP)$, and

$$
C(T)=(1\otimes P)T\in\operatorname{Sym}^2K\otimes G .
$$

Every scalar component of the physical correction $p$ belongs to $\mathcal P$. Put $S_0=\ker P$ and $m=\dim S_0$. For general $y$ let $G_y$ be the total span of $zP(E_y)$ over $z\in K^*$. If $b$ is general, symmetry on $U_y$ gives $G_y=bP(E_y)$. In particular

$$
r_0=\dim G_y,\qquad \dim(E_y\cap E_b)=t-r_0.
$$


In fact $r_0\le t-2$. Use the isomorphism given by $b$ to identify $U_y$ with $E_y$, and let $A,B$ be the endomorphisms given by the two other basis contractions on $Y$. They have no common eigenvector, since otherwise the corresponding nonzero pair would have joint columns on a line, excluded by [the column test](../pencil/pure.md). Symmetry gives $w[A,B]=0$ for every scalar row $w$ of $bP|_{E_y}$. The commutator has rank at least two. In rank zero the maps share an eigenvector. If $[A,B]=uv^t$ has rank one then $v^t W u=0$ for every word $W$ in $A,B$. Induct on its length. Swapping adjacent letters introduces a product of shorter such scalars, and expanding $\operatorname{tr}([A,B^{j+1}]A^i)=0$ gives $j+1$ equal copies for a word with $i$ copies of $A$ and $j$ of $B$. The generated invariant subspace from $u$ therefore lies in $\ker v^t$. The restrictions commute there and share an eigenvector, a contradiction.

By $S_0\subset E_y\cap E_b$ we have $m\le t-r_0$. We claim the inequality is strict. If equality holds, $E_y\cap E_b=S_0$. Take $T\in U_y$ with $bT\in S_0$. Then $bP(zT)=zP(bT)=0$ for all $z$, so $zT\in E_y\cap E_b=S_0$. This supplies $m$ independent elements of $\mathcal T_0=\mathcal T\cap(K\otimes S_0)$ on every general $U_y$. Two general such local spaces are disjoint, giving at least $2m$ elements.

But $\mathcal T_0\subset\operatorname{Hom}(S_0^*,K)$ satisfies (3) of [the zero-correction bound](zero-rows.md). The row map there is the restriction of $R$ to $S_0$. Its total coefficient space is $S_0^*$ by the radial identification on any general $E_y$. When $MT=0$ the terms $\sum_i F(Mk_i,s_i)$ vanish by linearity, and the square correction vanishes since $p|_{S_0}=0$. The bound (4) there contradicts $2m$ for $1\le m\le3$. This proves strictness.

## 4. Reduction to seven symmetric matrices

If $r_0=0$, then $P=0$ since the $E_y$ span $\mathcal S$, giving $m=s=t$, impossible. Thus $t=3,\ r_0=1,\ m\le1$. The lines $G_y$ must be fixed, since two distinct ones would give $P(E_y\cap E_b)=0$, contrary to $m<2$. They span $G$, so $\dim G=1,\ s=4$. The map $C$ is injective by the zero-correction bound for $m\le1$. Its image is a seven-space in the symmetric square of the image of $P:\mathcal S\to K$. This forces $m=0$.

Identify $\mathcal S$ with $K$ by $P$. The contraction kernel in $\mathcal T$ has dimension three for general $y$, and its local tensors have rank at least two by the column test. The word identity of §1 supplies (1) of [the seven-space obstruction](seven.md) with $u=\pi$. For each local rank-two tensor the two radial physical inputs are $CR(xy)$ by that identity and their joint columns are the support plane by the column test. The seven-space obstruction now gives the contradiction.

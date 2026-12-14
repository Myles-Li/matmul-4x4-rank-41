# Rectangular bounds and support estimates

This appendix concerns exact bilinear rank over $\mathbb C$. It is used in [the proof for five paired rows](profile.md). The one imported rank inequality is $R(4,2,4)\ge26$, stated and attributed in the [source catalogue](sources.md). The other numerical inputs are proved below.

## 1. Restrictions and substitution

For a matrix space $\mathcal D$ of dimension $t$, write $c(\mathcal D)$ for the rank of

$$
(M,B)\longmapsto MB,\qquad M\in\mathcal D
$$

where $B$ has four unrestricted columns. Transposing $\mathcal D$ preserves this rank by interchanging the other two arguments of the trilinear pairing. We will use the following bounds in formats with at most four rows and columns.

| Dimension $t$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Lower bound $c_t$ | 4 | 8 | 12 | 14 | 18 | 20 | 21 | 22 |

For a hyperplane of $4\times2$ we use 24, and for a hyperplane of $4\times3$ we use 29. These two stronger statements depend on the specified ambient rectangle.

Here and below, an unused subspace of an input can be used to set specified linear forms to zero if their restrictions there are independent. Solve for a linear correction in that subspace. This preserves the required restricted output and eliminates those summands. The same applies to the output tests of a trilinear formula. Corrections in different slots can be used together when the value stays unchanged for every choice of both corrections.

Project the column space of the matrices of $\mathcal D$ to a quotient, or restrict the argument of these matrices to a hyperplane, whenever this preserves the dimension of $\mathcal D$. These are tensor restrictions. In the resulting minimal $a\times b$ rectangle, every general $x\in\mathbb C^a$ admits a nonzero $y\in\mathbb C^b$ with $xy^t\in\mathcal D$, since otherwise one could quotient by $x$. The second-input forms on all $r$ terms separate the $4b$ entries of $B$, since a common kernel of the matrices in $\mathcal D$ would permit another restriction. At $xy^t$, the $j$ active output matrices span all $4a$ dimensions. Indeed, they span at least $x\otimes\mathbb C^4$, and no proper space on the finite list of spans of subsets contains that space for general $x$. The active second forms have rank at least $4b-r+j$. The rank of the resulting linear map gives

$$
4\ge 4a+4b-r,\qquad ab\ge t.                    \tag{1}
$$

This proves the first three bounds and reduces dimensions 4, 5 and 6, up to transposition, to a full $2\times2$ rectangle, a hyperplane of $3\times2$, and a full $3\times2$ rectangle. Each further dimension adds at least one term by restriction to the kernel of one nonzero first form.

## 2. The alternating tangent calculation

Consider a full rectangle or a hyperplane $x^t P y=0$ on rank-one inputs, where the normal $P$ has rank at least two in the hyperplane case. This family is irreducible and spans the matrix space. For a hyperplane this follows because its bilinear polynomial is irreducible, and any other bilinear polynomial vanishing there must be a scalar multiple. Both projections are dominant in the formats used here. Discard zero terms and take a general point $xy^t$ of the family. With $D$ the invertible diagonal of first forms, $V$ the vector of second forms, and $W$ output synthesis, one has

$$
W D V(B)=xy^t B,\qquad
   W D_s V(B)=(p_s y^t+x q_s^t)B
$$

for each tangent $s=(p_s,q_s)$, where $D_s$ is the first diagonal at $p_s y^t+xq_s^t$. Both $W$ and $V$ have full rank by dominance. Put

$$
U=\{B:y^tB=0\},\quad U'=\{C:x^tC=0\},\quad
 Q=\ker W/DV(U),\qquad k=\dim Q=r-4(a+b-1).
$$

For $y^t d=x^t e=1$ define

$$
f_s B=[D_s V(B)-DV(d q_s^t B)],\qquad
 g_s C=D_s W^t C-DW^t(e p_s^t C).
$$

Here $B\in U,\ C\in U'$. The first representative belongs to $\ker W$. The second belongs to $\ker V^t$ and defines a functional on $Q$ by the pairing $g^tD^{-1}f$.

Expanding the two pairings and cancelling their diagonal product term yields

$$
[g_t C,f_s B]-[g_s C,f_t B]
   =(p_s^t C)\cdot(q_t^t B)-(p_t^t C)\cdot(q_s^t B).              \tag{2}
$$

A tangent varying only $x$ nontrivially modulo $x$, together with one varying $y$ nontrivially modulo $y$, gives a right side of rank four. Hence $k\ge2$. This proves the bound 14 in the full $2\times2$ rectangle and 18 for the hyperplane of $3\times2$ with normal of rank two. For a rank-one normal, put the missing entry in the last row. The outputs span all twelve dimensions. Use four output pivots in that row and set the entire last row of the first matrix to zero. The remaining full $2\times2$ problem costs 14, again giving 18.

## 3. Two tangents varying the column and one varying the row

For full $3\times2$ and for a hyperplane of $4\times2$ with rank-two normal, choose independent pure column directions $p_1,p_2$ modulo $x$. In the hyperplane case these lie in $(Py)^\perp$. Choose $z$ independent of $y$ and $p'$ making $p'y^t+xz^t$ an allowed tangent. In the hyperplane case the single equation is solvable since $Py\ne0$. Denote the three diagonals by $D_1,D_2,D'$. Let $B_0(u),B_1(u)$ have the two row evaluations $(y^t B,z^t B)$ equal to $(u,0),(0,u)$, respectively.

Put $F_i(u)=D_i V(B_1(u))$ and $G(u)=D'V(B_1(u))-D V(B_0(u))$. They take values in $\ker W$. Use brackets for reduction to $Q$, and let $l,m$ be the ranks of

$$
(u,v)\mapsto [F_1(u)+F_2(v)],\qquad
 w\mapsto ([F_2(w)],[-F_1(w)]) .
$$

Then $l\le k,\ l\le2m$. The map

$$
(u,v,w)\mapsto
 \big([F_1(u)+F_2(v)],[-G(u)+F_2(w)],[-G(v)-F_1(w)]\big)
$$

has rank $8+m$. Indeed, in its kernel each representative lies in $DV(U)$. Multiply them successively by $D',D_1,D_2$, sum, and apply $WD^{-1}$. By commutativity the result is $p_1u+p_2v$. Membership of the three representatives in $DV(U)$ puts that result in $x\otimes\mathbb C^4$. Hence $u=v=0$, proving the rank claim. Consequently

$$
8\le l-m+2k\le 5k/2 .
$$

Thus $k\ge4$, proving both 20 and 24. If the $4\times2$ hyperplane normal has rank one, the same four-output elimination as before leaves full $3\times2$, which costs 20. This finishes the small table and the special bound 24.

## 4. A hyperplane of four by three

If the normal has rank one, delete the column containing the missing entry. The second input row that it multiplies allows four independent substitutions, since in the original hyperplane every nonzero column direction can be detected. Full $4\times2$ then costs 26.

For a normal $P$ of rank at least two, suppose $r\le28$. In §2 this gives $k\le4$. Two general tangents $s,t$ have independent column directions modulo $x$ and independent row directions modulo $y$, as their only condition is

$$
p_s^t P y+x^tP q_s=0 .
$$

The right side of (2) has rank eight. It follows that $k=4$, and on $U'$ one has

$$
\ker(g_s,g_t)=\{C:p_s^t C=p_t^t C=0\}.
$$

Indeed the left kernel on the right contains $\ker(g_s,g_t)$, which has codimension at most eight, and the pairing has rank eight. Fix general $s$ with $p_s^t P y\ne0$. For a fixed general $q_t$ the choices of $p_t$ run over an affine plane modulo $x$, whose projection modulo $x,p_s$ fills a two-space. The kernels just displayed for two choices with independent projections sum to $\ker(p_s^t|_{U'})$. Therefore

$$
g_s C=G_s(p_s^t C)
$$

for an isomorphism $G_s:\mathbb C^4\to Q^*$. Comparing $s,t,s+t$, and varying the two row evaluations independently, gives the same $G_s=G_t=G$ for general pairs. The formula with this fixed $G$ holds on all tangents by linearity.

Take a pure column tangent $p$ nonzero modulo $x$. Pair it with $s$ whose column direction is independent modulo $x,p$, and restrict to $p^t C=0$. In (2) the right side vanishes, $g_p C=0$, and $g_s C$ runs over all $Q^*$. Thus $f_p=0$. It follows that $D^{-1}D_p$ preserves $V(U)$. A nonzero eigenvector has support on a set of equal diagonal entries. For each possible support of a nonzero $V(B)$, fix one such $B_*$ in advance. On the eigenvector support this gives $D_p V(B_*)=\lambda D V(B_*)$. Hence $(p-\lambda x)y^t B_*=0$, impossible for general $y$ by the finite choice of $B_*$. This proves 29.

### 4.1 Full four by three

We also need $R(4,3,4)\ge31$ for the line support bound. Assume a formula has at most thirty terms, with zero terms discarded. No first coefficient has rank one. Indeed, for such a coefficient $u z^t$, restrict $M z=0$, removing one term. The other second forms separate $B=z b^t$. Otherwise, at such a nonzero $B$ in their common kernel, only one output matrix could contribute for all $M$, whereas $MB$ spans four dimensions. Use four independent restrictions to eliminate four terms. This leaves at most 25 for $4\times2$ times $2\times4$, contrary to 26.

Two first coefficients $A,N$ can be chosen with combined column support of dimension at least three and with no nonzero rank-one combination. The first coefficients span the full twelve-space.

* If all have rank two, some pair has both column planes and row planes distinct. Otherwise all share one of these planes, by considering two with different column planes and then any third coefficient. A rank-one update changing both planes of a rank-two matrix must raise the rank. In fact the updating column and row must both be outside the old spaces, so a nonzero three-minor results.
* If some $A$ has rank three, suppose no pair is available. Then each nonproportional coefficient can be scaled to $A+u_i v_i^t$. Choose one update $u v^t$ with $u$ outside the column space of $A$. The resulting coefficient still has rank three by projecting modulo $u$. Any update sharing neither line with this one gives a difference of rank two. A combination retaining $A$ cannot have rank one either, since it would write the rank-three $A$ as a sum of three rank-one matrices with one column outside its column space.

Thus every update shares $u$ or $v$. If one shares only $u$, repeat the comparison using that update to conclude that all share $u$. Otherwise all share $v$. In either case their span together with $A$ has dimension at most five, a contradiction.

Over general $[y]\in\mathbb P^2$, take $[x]$ in the line determined by $x^t Ay=x^t Ny=0$. The two vectors $Ay,Ny$ are generically independent. We use the elementary fact that two linear maps whose values are pointwise dependent are proportional when their combined images span at least two dimensions. If one has rank at least two, compare inputs with independent images and their sum, then include vectors in its kernel by another sum. If both have rank one, dependence forces their image lines to agree.

The $x$'s span all four dimensions. Otherwise, some fixed nonzero covector belongs to every general $\langle Ay,Ny\rangle$. Modulo that line, the preceding fact forces a pencil member of rank at most one. The family on the general open set is irreducible of dimension three. Its $x$-image has dimension at least two, because a curve containing a projective line would have to be that line. In characteristic zero the differential of each projection has general rank equal to the dimension of its image.

Use the active terms along this family, with number $j\le28$, and write $D,V,W,Q$ as in §2 for those terms. Both $V$ and $W^t$ are injective by the two spans. The values $k=j-24\le4$ and identity (2) still apply, since the inactive terms also vanish on the tangents. Both projected tangent ranks are at least two, so again $k=4$.

If the $x$-projection has rank three, the kernel argument of §4 applies verbatim. For fixed general $s$, a general $t$ has column direction projecting densely to the space modulo $x,p_s$, and a nonzero pure column tangent exists. This gives the same contradiction.

Otherwise the $x$-projection has rank two. Take a pure row tangent $q\ne0$, choosing the lift with $p_q=0$ and $q_q$ independent of $y$. The subspace

$$
E=\{C\in U': p_s^t C=0\text{ for every tangent }s\}
$$

has dimension four. The common kernel calculation in §4 shows that all $g_s$ vanish on $E$, first for general $s$, then for every $s$. Thus for $C\in E$,

$$
D^{-1}D_s W^t C=W^t C_s,\qquad x^t C_s=0.
$$

Indeed the functional vanishes on $\ker W$, and applying $V^tD$ gives the second identity. Commuting the two diagonal ratios associated to $s,q$ and applying $V^tD$ gives

$$
(p_s y^t+x q_s^t)^t C_q=(x q_q^t)^t C_s.
$$

Thus $C_q\in E$. The diagonal $D^{-1}D_q$ preserves $W^t E$, and a nonzero eigenvector gives the support contradiction of §4 with $x$ in place of $y$. Each fixed nonzero test on the finite list of supports is detected by general $x$, since the family spans. This proves 31.

## 5. Bounds on the original forty labels

All statements here concern the forty original coefficients, with multiplicities. Trace cyclicity and transposition put the tested side in the inner position of the first factor. Split inner dimensions as $s+(4-s)$, so the product is $M_1 B_1+M_2 B_2$. For a set of $m$ labels, let $a$ be the rank of the selected first forms on $M_2$ and $b$ that of the other second forms on $B_1$. Then

$$
m\ge c(E_1)+a,\quad
 40-m\ge c(E_2)+b,\quad
       \dim E_1=4s-b,\quad\dim E_2=4(4-s)-a .                       \tag{3}
$$

Here $E_1$ is the common kernel on $B_1$, and $E_2$ is the common kernel on $M_2$. For example, take $B_2=0,\ B_1\in E_1$, and use $M_2$ to eliminate $a$ selected first forms. The other bound exchanges roles.

We use the following consequences.

* **Plane and hyperplane supports.** A fixed support plane contains at most eight coefficient matrices. If nine were selected with $s=2,\ a=0$, the bound 26 gives $b\le5$, so $E_1$ has dimension at least three and costs at least 12. A fixed support hyperplane contains at most eighteen. Selecting nineteen with $s=3,\ a=0$, the outer product on the complementary block has sixteen independent outputs, giving $b\le5$ and $\dim E_1\ge7$.
* **Projection away from a support plane.** If the projected rank is at most one, at most ten coefficients are possible. Selecting eleven with $s=2,\ a\le1$ gives $b\le5$ by 24 on a hyperplane, whereas $m\ge12$. For projected rank at most two the cap is sixteen. Selecting seventeen with $a\le2$ gives $b\le3$ by 20 on six dimensions, whereas $E_1$ costs at least 18.
* **Projection away from a support line.** Projected rank at most one allows at most nine labels. Select ten with $s=1,\ a\le1$. By the hyperplane estimate 29, $b\le1$, so $\dim E_1\ge3$ and $m\ge12$.
* **Line support.** A fixed line contains at most seven. Select eight with $s=1,\ a=0$. By 31 on the full complementary rectangle, $b\le1$ and $m\ge12$.

A support subspace on one side of a matrix means that all its columns, or all its rows for the opposite side, lie in that subspace. Projection away from it means the quotient by the full matrix space with that support.

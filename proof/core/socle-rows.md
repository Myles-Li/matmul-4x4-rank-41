# A local row module is killed by the maximal ideal

This calculation at a point with multiplicity uses the actual active table. It applies to both simultaneous systems in [the two-projection reduction](two-projections.md). As usual $K,O,J$ have dimension four, $L$ is annihilated by the two first anchors spanning $S\subset O^*\otimes K$, and $W D_M V(B)=MB$ for $M\in L$. The pencil is free of rank-one matrices, has a member of rank at least three and has full combined $O^*$-support. Write $a_i$ for the first reads. The [physical row-plane inequality](../pencil/rows.md) says that for $0\ne z\in K$ and any subspace $J_1\subset J$ of dimension $p\ge2$, the active first reads whose second reads see $z\otimes J_1$ have rank strictly larger than $p$ on $L_z=\{M\in L:Mz=0\}$.

Let $A$ be a local complex Artin Gorenstein algebra with maximal ideal $\mathfrak m$ and socle $\mathbb C\eta$. Let $v\in K\otimes A$ have nonzero residue $z$, with one coordinate normalized to 1. Suppose its coordinates generate $A$ as an algebra. Set

$$
X=\{M\in L\otimes A:Mv=0\}.
$$

Evaluation at $v$ is onto, since it is onto in the residue field and one can use an invertible minor. Thus $X$ is free, and commutes with reduction modulo any ideal. Suppose $u\in A^{38}$, an $A$-linear map $h:X\to J\otimes A$, and

$$
D_M u=V(v\otimes h(M))\quad(M\in X).
                                                                  \tag{1}
$$


We prove

$$
H=h(X)\subseteq \eta J,\qquad \dim_\mathbb C H\le1.        \tag{2}
$$

If some $u_i$ is a unit, then $\dim_\mathbb C A\le3$. In particular multiplicities are curvilinear. The argument uses general elements of a module killed by $\mathfrak m^2$ and does not require any bound on the embedding dimension at the start.

## 1. Two facts on the socle

Write $\bar K=K/\langle z\rangle$ and let $\bar S$ denote the projection of the anchors to $O^*\otimes\bar K$. It is two-dimensional, since $S$ contains no nonzero rank-one member. For any $d\in A$ the same word equation holds with $d u,d h$.

If $d H\subset\eta J$, then $\dim d H\le1$. Indeed write $d H=\eta J_1$. For every $i$ for which $V_i$ is nonzero on $z\otimes J_1$, the element $d u_i$ is nonzero. On the kernel of $d h$, the reduction of $a_i$ vanishes: a nonzero value in the residue field would lift to a unit annihilating $d u_i$. The reduction of this kernel has codimension $\dim J_1$ in $L_z$, since $d h$ already factors through $L_z$ by annihilation by $\mathfrak m$. The physical row-plane inequality proves the assertion.


If $d h(M)=\eta j\,\ell(\bar M)\ne0$, then some $i$ detecting $z\otimes j$ has $a_i|_{L_z}\ne0$. Otherwise all such forms are $a_i(M)=c_i(Mz)$ on $L$, and the $c_i$ span $O^*$ by decoding $Mz\otimes j$ from $z\otimes j$. Choose four independent ones. Write $v=z+v_+$ using the normalized coordinate, so $v_+\in\bar K\otimes\mathfrak m$ in the corresponding splitting. Choose any representative $\tilde\ell\in O^*\otimes\bar K$ of $\ell$. For each of our four indices,

$$
-d u_i c_i(Mv_+)=\eta V_i(z\otimes j)\ell(\bar M)
                 \quad(M\in X).                                      \tag{3}
$$

If $c_i\otimes\bar K$ meets $\bar S$ trivially, the three coefficients of $c_i M|_{\bar K}$ on $X$ are independent modulo $\mathfrak m$, so form a split system over $A$. Then (3) implies $d u_i v_+=\eta w_i$ and $c_i\otimes w_i$ represents a nonzero multiple of $\ell$. Thus in all cases each of the four independent summands $c_i\otimes\bar K$ meets $\bar S+\langle\tilde\ell\rangle$ nontrivially. That space has dimension three, a contradiction.

## 2. Excluding the next layer

Suppose $\mathfrak m H\ne0$. Choose $b\in A$ with $\mathfrak m^2 b H=0$ and $\mathfrak m b H\ne0$, using the last nonzero power acting on $H$. For all $t\in\mathfrak m$, the maps $t b h:X\to\eta J$ factor through $L_z$ and have rank at most one. Hence they have either a common image line or a common linear functional on $L_z$. Indeed two rank-one summands with different lines on both sides would sum to rank two, and a family with two distinct lines on one side then has one line on the other.

Even in the common-image case $\eta\langle j\rangle$, choose a detecting $i$ with $a_i|_{L_z}\ne0$ by §1. For all $t$, evaluation at some $M$ with $a_i(M)$ a unit gives $t b u_i\in\eta\mathbb C$, and the $i$-th equation then shows that every nonzero functional is proportional to $a_i|_{L_z}$. Thus we always have a common functional $\ell$.

Put $H'=bH$ and $H'\cap\eta J=\eta J'$, of dimension $r$. Choose $M_0\in X$ with $\ell(\bar M_0)=1$, and $v'=b h(M_0)$. Since all the maps $t b h$ have the common functional, $H'$ is the complex span of $v'$ and $\eta J'$. Also $0\ne\mathfrak m v'\subset\eta J'$. Hence

$$
\dim H'/\mathfrak m H'\le r .
$$

The reduction of the kernel of $b h$ has this codimension in $L_z$, by right exactness of reduction. For every $i$ detecting $z\otimes J'$ we have $b u_i\ne0$, so $a_i$ vanishes on this reduced kernel. The physical row-plane inequality forces $r=1$.

Consequently $H'=A v'$ has length two and $B=A/\operatorname{Ann}(H')\simeq\mathbb C[\epsilon]/(\epsilon^2)$. We have $b h(M)=\ell_B(M)v'$ for a surjective $B$-linear form on $X_B$ with residue $\ell$. Write $J'=\langle j\rangle$. For each $i$ detecting $z\otimes j$, the map $H'\to A,\ h_1\mapsto V_i(v\otimes h_1)$ is injective, since it is injective on the socle and every nonzero submodule meets the socle. In particular
$\operatorname{Ann}(b u_i)\subseteq\operatorname{Ann}(H')$ by (1). For every $M$ lifting a member of $\ker\ell_B$, we have $b u_i a_i(M)=0$. It follows that $a_i|_{X_B}$ is a multiple of $\ell_B$.

At the residue point all those $a_i|_{L_z}$ are multiples of $\ell$. Furthermore their complex span on $L$ contains every form $M\mapsto c(Mz)$, $c\in O^*$, by decoding $Mz\otimes j$. Thus each $c(Mz)|_{X_B}$ is a multiple of $\ell_B$ with coefficient having zero residue. Write $v_B=z+\epsilon w$, with $w\ne0\bmod z$ since the coordinates generate $B$. On $X_B$, $c(Mz)=-\epsilon c(\bar M w)$. We conclude that $c\otimes\bar w\bmod\bar S$ belongs to the line of $\ell$ for every $c\in O^*$. This is impossible, since a four-space modulo a two-space has image of dimension at least two. This proves (2).

## 3. Bounding the local length

Assume $u_i$ is a unit and $\dim A>1$. At the residue point $a_i|_{L_z}=0$, so $a_i(M)=c(Mz)$ on $L$ for a nonzero $c\in O^*$. By (2) it vanishes on $X$ modulo $(\eta)$. Over $A'=A/(\eta)$ this gives

$$
c\otimes z=e\otimes v\pmod{S\otimes A'}
$$

for some $e\in O^*\otimes A'$ with residue $c$. For any tangent vector $w$ of $v$ over $A'$ we have $c\otimes\bar w\in\bar S$. The space of such vectors in $\bar K$ has dimension at most one: otherwise all of $\bar S$ would be in $c\otimes\bar K$ and every anchor would have rank at most two. The coordinates of $v$ generate, so $A'$ has embedding dimension at most one.

If $A'$ has length at least three, pass to its quotient $\mathbb C[t]/(t^3)$ and write $v=z+t w+t^2w'$, $e=c+t c'+t^2 c''$, with $\bar w\ne0$. The anchors contain

$$
c\otimes w+c'\otimes z,\qquad
             c\otimes w'+c'\otimes w+c''\otimes z.
$$

The first has rank at least two, so $c,c'$ are independent. Projection modulo $z$ shows that the two tensors are independent. Their combined $O^*$-support has dimension at most three, a contradiction. Hence $\dim A\le3$; a local Gorenstein algebra of length at most three is curvilinear, since at length three a square-zero maximal ideal of dimension two would violate the socle condition.

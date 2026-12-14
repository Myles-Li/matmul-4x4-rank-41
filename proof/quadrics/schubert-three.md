# The rank-three relation on a Schubert component

Use the notation and hypotheses of [the Schubert reduction](schubert5.md), with $s=5,\ b\ge3$, and suppose the supported squares have a relation of rank three. By the [square-divisor calculation](square-divisor.md), for a general $y\in K_0^\perp,\ Y=\ker y$, the radial input space $N=P_y$ has dimension three. We use this entire space in the Schubert reduction, since it is the image of the relation. Put

$$
s_y=R_\eta|_N,\qquad R_{(u,0)}|_N=e(u)r_y\quad (u\in Y).
$$

The second formula follows from (3) of that reduction. The span of the two maps $r_y,s_y:N\to J$ contains a map of rank three by injectivity of the physical lift and (2) there.

## 1. Both factors vanish on the fixed plane

We will show

$$
e\in K_0^\perp,\qquad L(K_0\odot K)\subset K_0,
                   \qquad\operatorname{rank}s_y\le1.                   \tag{1}
$$

The binary cubic $\beta(t)=t\wedge L(t^2)$ on $K_0$ is nonzero by finiteness of pure points. Here $L(t^2)\in K_0$ by the choice of splitting. On each local algebra of its degree-three zero divisor we have

$$
L(t^2)=\alpha(t)t,\qquad
                     T_{t^2}=t\otimes(t,\alpha(t)).
$$

Take an affine coordinate representative of $t$ there. The pure word is nonzero at its closed point and every $M\in N$ kills $t$ identically. Thus the [socle row bound](../core/socle-rows.md) makes $e(t)r_y+\alpha(t)s_y$ a socle multiple of a map of rank at most one.

In the span of $r_y,s_y$, the maps of rank at most one span a space of dimension at most one. Otherwise that entire span would have rank at most two. Apply any nonzero functional annihilating this smaller space, writing $\gamma,\delta$ for its values at $r_y,s_y$. We obtain $\gamma e(t)+\delta\alpha(t)=0$ on each local algebra. Thus the vector quadratic

$$
\gamma e(t)t+\delta L(t^2)
$$

vanishes on a binary divisor of degree three and is identically zero. This requires $\delta=0$, since otherwise $\beta$ vanishes identically. Hence $\gamma\ne0$ and $e|_{K_0}=0$. As every such functional kills $s_y$, we also have $\operatorname{rank}s_y\le1$. The remaining inclusion in (1) now follows from the internal-factor case of §3 in the Schubert reduction.

## 2. Two representations with complementary supports

In the rest of the proof write $\mathcal L$ for the original fourteen-space of first inputs, to distinguish it from the linear map $L$ on symmetric tensors. Write $F(a,t)$ for $F(a,(t,0))$, and abbreviate $R_{(t,0)}$ to $R_t$. Let

$$
N=\{x y:x\in H\},\qquad \dim H=3,\qquad
 T=\{i:a_i|_N=0\},\qquad V_0=V(K_0\otimes J).
$$

All supports in this proof refer to the 38 active labels. A coordinate subspace such as $\mathbb C^T$ is extended by zero to all these labels.

First,

$$
\dim(V_0|_T)\le 2.                              \tag{2}
$$

Indeed for each general $t\in K_0$, use $D=\langle t,k\rangle$ with $k$ general in $Y$. The lift on $N$ has rank three and lands in $t\otimes J$. All its physical words vanish on $T$. Thus $V(t\otimes J)|_T$ has dimension at most one, and two such $t$'s suffice.

Second, using (1), $R_t|_N=0$ for every $t\in K_0$. Fix any $u\in K$ with $y(u)=1$. The identity (4) of [the simultaneous system](../core/universal-system.md) for $t\odot u\in Q^\perp$ gives, at $M=x y\in N$,

$$
2D_M\lambda(t\odot u)
       = F(x,t)+V\bigl(t\otimes R_u(M)+2L(t\odot u)\otimes s_y(M)\bigr).
$$

Here $\lambda(C)=\pi(T_C)$. Consequently

$$
F(H\otimes K_0)\subset \mathbb C^{T^c}+V_0 .       \tag{3}
$$

For a general $t\in K_0$ the image of $F(H,t)$ modulo the full physical space $V$ has dimension three. In fact at a general ordinary normal $z$ one has $E_z=\ker z\oplus\mathbb C\eta$, and every nonzero member of $E_z$ is injective on $O$ by the [radial kernel formula](../planes/radial-kernel.md). Taking $t$ on $K_0\cap\ker z$ gives the assertion, since the resulting projective $t$ is general.

We have proved that $F(H\otimes K_0)$ cannot also be contained in $\mathbb C^T+V_0$. Indeed the common image of $\mathbb C^T+V_0$ and $\mathbb C^{T^c}+V_0$ modulo $V_0$ has dimension at most two by (2). A representative on $T$ must be the restriction to $T$ of an element of $V_0$.

## 3. The fifth row and the binary map must have full remaining ranks

Put $L_0=L|_{\operatorname{Sym}^2 K_0}$. For $C\in\operatorname{Sym}^2 K_0$ and $M\in N$ one has

$$
D_M\lambda(C)=V(L_0(C)\otimes s_y(M)).             \tag{4}
$$

If $s_y=0$ or $\operatorname{rank}L_0\le1$, there is a pencil of $C$'s with the right side zero on all of $N$. For these $C$, the word $\lambda(C)$ is supported on $T$. For arbitrary $M\in\mathcal L$, the same first word identity now gives

$$
F(M C)+F(M L_0(C),\eta)\in\mathbb C^T+V_0,          \tag{5}
$$

where $F(M C)$ denotes linear evaluation on the tensor $M C\in O\otimes K_0$.

If $\operatorname{rank}L_0\le1$, take the pencil in its kernel. The tensors $MC$ span all $O\otimes K_0$. To see this, restriction of $\mathcal L$ to $K_0$ is unrestricted or subject to a single linear constraint of rank two. Indeed the constraints are the anchors supported on $K_0$, and the pencil has a member of rank at least three but no member of rank one. Take two independent invertible binary matrices in the pencil of $C$'s, possible since the rank-one conic contains no line. Even with a constraint $A$, the two annihilator lines represented by $A C^{-1}$ are distinct, as $A$ has rank two. Thus (5) contradicts §2.

If $s_y=0$, (5) holds for all $C$, and we need the simultaneous span of $(MC,ML_0(C))$. It is all $O\otimes(K_0\oplus\mathbb C\eta)$. An annihilator with components $P\in O^*\otimes K_0^*,\ q\in O^*$ would give

$$
P C + q\,L_0(C)^t=\ell(C)A
$$

for all $C$, in any fixed binary basis. The right side is zero if there is no constraint. If $\ell\ne0$, take an invertible $C$ in its kernel. All columns of $P$ are then in the span of $q$, forcing $\operatorname{rank}A\le1$, impossible. With right side zero, if $q\ne0$ then $P$ again has columns in the span of $q$. This forces $L_0(C)=C\phi$ for every $C$, contrary to $\beta\ne0$. Thus $q=P=0$, proving the full span. Again (5) contradicts §2.

It remains to treat $\operatorname{rank}L_0=2,\ s_y=j\ell$ with $j\in J,\ \ell\in N^*$ nonzero.

## 4. The complementary restriction is zero

We may assume that there is no rank-two relation, by the [rank-two case](schubert-pair.md). Formula (4) and surjectivity of $L_0$ give

$$
V_i(K_0\otimes j)=0
         \quad\text{unless}\quad a_i|_N\text{ is a nonzero multiple of }\ell.
                                                               \tag{6}
$$

We claim that $r_y$ maps $N$ isomorphically onto $J/\langle j\rangle$ after projection. If a nonzero $M\in N$ maps to zero, then for every general $D$ as in §2,

$$
H_D(M)= C_D e\otimes r_y(M)+L(C_D)\otimes s_y(M)
                             \in K_0\otimes\langle j\rangle .
$$

Here $C_D\in K_0\odot Y$, and both $C_De$ and $L(C_D)$ belong to $K_0$. Thus for $i$ in the generic support of the intrinsic word, $a_i(M)=0$ unless $a_i|_N$ is a multiple of $\ell$. Take $M'\in\ker\ell$ independent of $M$. The tensor $M\odot M'$ gives a rank-two relation among the supported squares, a contradiction.

In particular $J=r_y(N)\oplus\langle j\rangle$. By (6) the reads on $T$ already kill $K_0\otimes j$. The lift formula just displayed then shows that the same reads kill $C_D e\otimes r_y(N)$ for every general $D$. As $C_D e$ spans the line of $t$ by §4 of the Schubert reduction, we have proved

$$
V_0|_T=0.                         \tag{7}
$$


Take $0\ne C\in\ker L_0$. Its word is supported on $T$ by (4). Whenever $M\in\mathcal L$ has $MC\in H\otimes K_0$, its word identity reads

$$
D_M\lambda(C)=F(MC)+V(T_C R(M)).
$$

The right side vanishes on $T$ by (3) and (7), and the left side vanishes outside $T$. Both therefore vanish everywhere.

If $C$ is invertible on the binary space, prescribe $M C=x\otimes t$ with $t\in K_0$ general and $0\ne x\in H$. As in §3 there is at most one linear constraint on $x$, so such $x,M$ exist. This makes $F(x,t)$ physical, contrary to §2.

Otherwise scale $C=z^2$ with $0\ne z\in K_0$. We have shown that $D_M\lambda(z^2)=0$ whenever $Mz\in H$. On $Mz=0$ the word identity gives $V(z\otimes R_z(M))=0$, hence $R_z(M)=h(Mz)$ for a linear map $h:O\to J$. Evaluation at $z$ is surjective, since the anchor pencil has no rank-one member. Every first form in the support of this pure word therefore has the form $c_i(Mz)$ with $c_i$ vanishing on $H$. This contradicts the [hyperplane correction bound](../planes/hyperplane-correction.md), §§1–3. In its gauge the correction is the sum of $c_i(a)c_i(b)\lambda_i(z^2)W_i$, so it vanishes on $O\times H$, contrary to that bound.

All possibilities under $b\ge3$ have been excluded. Together with the rank-two case this proves $b\le2$ for a deficient-square Schubert component when $s=5$.

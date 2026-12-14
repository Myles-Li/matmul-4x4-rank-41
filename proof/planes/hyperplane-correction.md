# The five-row correction cannot be small on a hyperplane

This lemma applies to the five-dimensional case of the [simultaneous system](../core/universal-system.md), with the notation of [the two projections](../core/two-projections.md). In particular the ground field is complex, $L\subset\operatorname{Hom}(K,O)$ has codimension two, and the 38 active labels satisfy

$$
WD_M V(B)=M B,\qquad WD_M F(a,s)=a\otimes R_s(M)+\psi(M p(s),a),
 \qquad s\in E=K\oplus\mathbb C,\quad p(s)\in K
 \tag{1}
$$

where $p$ is projection, $[F(a,s)]=s(a)$ in the quotient by $V$, and $E$ embeds in the space of quotient-valued linear maps on $O$. On $E_y=Y\oplus\mathbb C$ for any general $y$, the row map $s\mapsto R_s$ is injective because its restriction to the two radial matrices already is. We allow changing gauge by replacing

$$
\begin{split}
  \psi(a,b)&\longmapsto\psi(a,b)+a\otimes h(b)+b\otimes h(a),\\
  R_s(M)&\longmapsto R_s(M)-h(M p(s)),\\
  F(a,s)&\longmapsto F(a,s)+V(p(s)\otimes h(a)).
 \end{split}
$$

Here $h:O\to J$ is any linear map. These changes preserve (1) and the radial injectivity since $xy\, p(s)=0$ for $s\in E_y$.

**Claim.** In any such gauge, for every hyperplane $H\subset O$,

$$
\dim \psi(O,H)\ \ge 2.                         \tag{2}
$$

The span of the values is understood. We prove a stronger statement for fixed planes, using the two word identities in (4) of [the simultaneous system](../core/universal-system.md).

## 1. Tests killing a plane

For a fixed plane $U\subset O$, write

$$
\begin{split}
    X_U&=\{M\in L:\operatorname{im}M\subset U\},\\
    \mathcal B&=F(U\otimes E),\\
    D_U&=\operatorname{span}\{\psi(x,a)\bmod U\otimes J:
                                       x\in O,\ a\in U\}
                     \subset(O/U)\otimes J .
 \end{split}
$$

We exclude two cases.
* $D_U=0$.
* $\dim D_U=1$, the projection of $L$ onto $\operatorname{Hom}(K,O/U)$ is surjective, and either $\dim\mathcal B\ge9$ or $\dim\psi(O,U)=1$.

In both cases every $b\in\mathcal B$ gives a relation on the products when the output tests $C$ kill $U\otimes J$ and annihilate $D_U$. Indeed (1) gives

$$
\sum_i b_i a_i(M)\langle C,W_i\rangle=0
                          \qquad(M\in L).                           \tag{3}
$$

Also $\mathcal B\cap\operatorname{im} V=0$. For a nonzero $V(B)$ in the intersection, all $M B$ lie in $D_U$ modulo $U\otimes J$, whereas any nonzero column of $B$ gives both dimensions of $O/U$ by surjectivity of evaluation on $L$.

In the first case $\dim\mathcal B\ge8$. Indeed choose general $y$ with $P_y\ne U$, possible by full combined anchor support. Then $F$ is injective on $U\otimes E_y$ even modulo $V$, by [the radial kernel formula](radial-kernel.md) §1. Its kernel there is contained in $P_y\otimes E_y$ and has no nonzero pure tensor.

In the second case $\dim\mathcal B\ge9$ is automatic if $\dim\psi(O,U)=1$. In that situation the terms $a\otimes R_s(M)$ and $\psi(Mp(s),a)$ in (1), for $a\in U$, take values in disjoint spaces by $D_U\ne0$. If $s\mapsto R_s$ has rank five the first term alone gives ten dimensions. Otherwise it has rank four, and a kernel generator $s_0$ satisfies $p(s_0)\ne0$ since $\ker p\subset E_y$. Thus $Mp(s_0)$ runs through $O$. Choose $a_0\in U$ with $\psi(O,a_0)\ne0$. Now $F(a_0,s_0)$ supplies an extra dimension beyond the eight from $F(U\otimes E_y)$, as required.

## 2. Disjoint positions

For each simultaneous tensor $T\in\mathcal T\subset K\otimes E$ with word $u(T)$, we have

$$
D_M u(T)=V(T R(M))+F(M T).
$$

The gauge terms cancel because the projection of $T$ to $K\otimes K$ is symmetric. For every nonzero $v\in E^*$, the columns $T v$ span at least two dimensions. Indeed for every general $y$ the local four-space contributes values in $Y=\ker y$ and at least one nonzero value, since its contractions span $E_y$ and $v$ does not kill all general $E_y$. A fixed line cannot lie in every general $Y$.

Select a subspace of $\mathcal B$ of dimension $8+\dim D_U$. It has a coordinate basis disjoint from a basis of first reads on $X_U$. Otherwise [the disjoint basis criterion](../quadrics/disjoint.md) gives a set of labels $I$ supporting $j$ independent vectors of the chosen subspace and $d$ independent first-read vectors of $X_U$, with $j,d>0$ and $|I|\le j+d-1$. If $d\ge3$, [the rectangular bounds](../rectangles/rectangle-bounds.md) §1 give $|I|\ge12+(d-3)>9+d-1$, so $d\le2$.

Take nonzero $M\in X_U$ with first reads supported on $I$. The space $\mathbb C^I$ maps to at most one dimension modulo $\mathcal B$, since $|I|-j\le1$. The first word equation puts all $V(T R(M))$ in $\mathbb C^I+\mathcal B$ because $MT\in U\otimes E$. As $\mathcal B\cap\operatorname{im}V=0$, the matrices $T R(M)$ thus span at most one dimension. Taking any nonzero column of $R(M)$ would contradict the preceding observation, so $R(M)=0$.

Now $WD_M$ maps $\mathcal B$ into the span of $\psi(\operatorname{im}M,U)$ by (1). On $\mathbb C^I$ its image therefore has dimension at most $1+2\operatorname{rank}M$. Yet this image contains all $MB$ for arbitrary second inputs, of dimension $4\operatorname{rank}M$, a contradiction.

## 3. Elimination and the hyperplane bound

Using (3), express the $8+\dim D_U$ selected first-times-output tensors in terms of the others on the indicated output tests. Absorb their second reads into the remaining terms. Then choose lifts of the projected first matrices, adjusting by $X_U$ to annul the disjoint basis of first reads. This does not affect the retained tests. We use the full inner-two bound 26 and the bound 24 for a hyperplane in four-by-two from [the rectangular appendix](../rectangles/rectangle-bounds.md) §§1–3, allowing permutations of slots and transposition.

* For $D_U=0$ and surjective first projection, the count $38-8-6=24$ on a full inner-two product is impossible.
* For $D_U=0$ and nonsurjective projection, $X_U$ has dimension seven. Indeed the two anchors cannot both belong to $U^\perp\otimes K$ by full combined support. The projected first space has dimension seven, and the count $38-8-7=23$ contradicts 24.
* For the second case of §1 the count $38-9-6=23$ on a hyperplane of output tests gives the same contradiction.

This proves (2). Indeed if $\dim\psi(O,H)\le1$, take a general plane $U\subset H$. The first projection is surjective because failure would require $U^\perp$ to be the full image of a rank-two pencil member, of which there are only finitely many. Thus one of the two cases in §1 holds.

## 4. The fixed-plane conclusion

In particular, the preceding argument proves for **every** plane $U\subset O$ that $D_U\ne0$. If the first projection onto $\operatorname{Hom}(K,O/U)$ is surjective, then

$$
\dim\psi(O,U)\ge2,\qquad
   \dim D_U\ge2\quad\text{if }\dim F(U\otimes E)\ge9.                \tag{4}
$$


## 5. A pure word requires four projective first directions

Suppose $T_z=(z^2,0)$ after choosing the fifth coordinate, with $R_z$ vanishing on $L_z=\{M\in L:Mz=0\}$. It therefore factors through $Mz$. Use a gauge as at the start to make $R_z=0$ on $L$. The first word equation shows that the word $u_z$ is supported on labels of the form $a_i(M)=c_i(Mz)$. Comparing the square identity in (4) of [the simultaneous system](../core/universal-system.md) with these supported squares and polarizing gives

$$
\psi(a,b)=\sum_{i\in\operatorname{supp}u_z}
                                (u_z)_i c_i(a)c_i(b)W_i .
$$

If all the $c_i$'s span at most two dimensions, choose $U$ killing them all to contradict §4. If there are exactly three projective directions spanning three dimensions, take any two whose span is not the image of a rank-two anchor member. Such a pair exists since at most two pencil members have rank two by [the radial setup](../pencil/radial.md) §4. For $U$ annihilated by that pair, the first projection is onto and $\dim\psi(O,U)\le1$, again contradicting §4. Thus there are at least four distinct projective first directions on this support, spanning at least three dimensions.

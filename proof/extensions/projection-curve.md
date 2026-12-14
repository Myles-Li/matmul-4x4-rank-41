# The curve of symmetric tensors over the projection line

Use the [simultaneous system](../core/universal-system.md) and [the reduction to two projections](../core/two-projections.md) in the case $s=6$.

**Proposition.** Suppose $P(\mathcal S)\subset K\otimes G$ has codimension two, $\dim G=2$, and $P$ is injective. Suppose its two defining equations on $z\otimes\gamma$, viewed as linear forms on $K$, are independent at every $[\gamma]\in\mathbb P G$. Suppose also the rank-one locus of $C(\mathcal T)$ defined by $z^2\otimes\gamma\in C(\mathcal T)$ in $\mathbb P K\times\mathbb P G$ is finite. Then the complex length-forty table under consideration does not exist.

The degree calculation also allows the two defining equations to become dependent in finitely many directions as specified below. No reducedness is needed. In particular two points with the same parameter are counted together.

## 1. The two additional equations

Let $K,O,J$ have dimension four, with $M:K\to O$ and $B\in K\otimes J$. There are 38 active labels on the fourteen-dimensional space $L$, cut out by a pencil of first forms $A,N\in O^*\otimes K$. No nonzero pencil member has rank one, the general member has rank at least three, and the combined $O^*$-support is full. Write $D_M=\operatorname{diag}(a_i(M))$, $W D_M V(B)=MB$ on $L$, $V$ injective. Set $Q=\mathbb C^{38}/\operatorname{im}V$.

Identify $\mathcal S$ with its image in $K\otimes G$ and $\mathcal T$ with its image in $\operatorname{Sym}^2 K\otimes G$. These are a six-space and a ten-space. Also $\mathcal S\subset\operatorname{Hom}(O,Q)$. The word equation for $T=\sum_j z_j\otimes s_j\in\mathcal T$ is

$$
D_M\pi(T)= V\left(\sum_j z_j\otimes R_{s_j}(M)\right)
                         +\sum_j F(M z_j,s_j),                     \tag{1}
$$

where $[F(a,s)]=s(a)$. Its companion is

$$
W D_M F(a,s)=a\otimes R_s(M)+\sum_j\psi_{\gamma_j}(M k_j,a),
                  \qquad s=\sum_j k_j\otimes\gamma_j .            \tag{2}
$$

Here $\psi_\gamma$ depends linearly on $\gamma\in G$ and is symmetric in the two $O$-arguments.

Let $\mathcal D$ be the saturated rank-two subbundle of $K\otimes\mathcal O$ on $\mathbb P G$ whose general fiber is $D_\gamma=\{z:z\otimes\gamma\in\mathcal S\}$. Put $\deg\mathcal D=-a$. With no rank drops $a=2$, by the exact sequence

$$
0\longrightarrow\mathcal D\longrightarrow K\otimes\mathcal O
                            \longrightarrow\mathcal O(1)^2\longrightarrow0.
$$

Even with finitely many rank drops, $0\le a\le2$.

The ambient space $(K\otimes\mathcal S)\cap(\operatorname{Sym}^2 K\otimes G)$ has dimension twelve if $a>0$. Indeed a dependence of the eight equations on pairs of symmetric matrices would give fixed $x_1,x_2\in K^*$, not both zero, with

$$
x_1\odot f_1(\gamma)+x_2\odot f_2(\gamma)=0
                                \quad\text{for every }\gamma ,
$$

where $f_i(\gamma)\in K^*$ are the two defining forms. At a general $\gamma$ this forces $x_1,x_2$ proportional to $f_2(\gamma),-f_1(\gamma)$ by the same scalar, making the kernel plane constant. Thus two additional scalar linear equations cut out $\mathcal T$ in this space. The statements through §3 for $a=0$ require this same two-equation presentation and the six-dimensionality of $X$ below as additional hypotheses.

Inserting $\gamma$, the two equations induce

$$
\Theta:\operatorname{Sym}^2\mathcal D
                                  \longrightarrow\mathcal O(1)^2 .
$$

Its rank is at least one everywhere and two generically. Otherwise the finite rank-one locus would contain a whole projective line or meet every general fiber. Let $\mu_p$ denote the minimum order of its two-row minors at $p\in\mathbb P G$, and $d=\sum_p\mu_p$.

## 2. The degree and the local length

The line bundle $\ker\Theta$ has degree $-3a-2+d$, by taking determinants and accounting for the cokernel length $d$. Put

$$
b=3a+3-d,\qquad n=b-1 .
$$

Thus the kernel is represented by a nowhere zero $C_\gamma\in\operatorname{Sym}^2\mathcal D(n)$, and $T_\gamma=C_\gamma\otimes\gamma$ is the corresponding tensor of degree $b$ in $\mathcal T$. Generically $C_\gamma$ is invertible, since otherwise we would have infinitely many rank-one points. Write $e_p$ for the order of its two-by-two determinant, computed in local frames. Then

$$
\sum_p e_p=2n-2a=4a+4-2d.                 \tag{3}
$$


Work at $p$ over $R=\mathbb C[[t]]$ with uniformizer $t$. Set $\mu=\mu_p,\ e=e_p$. We describe the finite scheme on the ruled surface $\mathbb P(\mathcal D)$ cut out by the two equations $\Theta(v^2)=0$. One row is nonzero modulo $t$. Choose an affine coordinate $x$ of the projective line so its quadratic has unit leading coefficient, and normalize it to $f=x^2+u x+v_0$. In particular no part of the fiber scheme is omitted. The other equation, reduced modulo this one, becomes $t^\mu(l_0+l_1 x)$, where the pair $l_0,l_1\in R$ is primitive. The common exponent is indeed $\mu$, by eliminating the unit entry of the first row.

In the basis $1,x,x^2$, the functional corresponding to $C_\gamma$ is the primitive kernel vector

$$
(l_1,-l_0,\ u l_0-v_0 l_1)
$$

up to a unit. Its symmetric two-by-two determinant is $-l_0^2+u l_0 l_1-v_0l_1^2$, the negative of the determinant of multiplication by $l_0+l_1 x$ in $R[x]/(f)$. As that multiplication has a unit entry, the coordinate algebra

$$
A_p=R[x]/(f,\ t^\mu(l_0+l_1 x))
             \simeq R/(t^\mu)\oplus R/(t^{\mu+e})                 \tag{4}
$$

as an $R$-module.

The functional on $R[x]/(f)$ with the displayed moments descends modulo $t^{\mu+e}$ to a linear map

$$
\tau:A_p\longrightarrow R/(t^{\mu+e}).
$$

In fact it kills $l_0+l_1x$, and on $x(l_0+l_1x)$ gives the determinant of $C_\gamma$ up to a unit. These two elements suffice after multiplication by $t^\mu$. Adjust the scalar unit of $\tau$ to match the chosen local representative.

We use [the local row-module lemma](../core/socle-rows.md) on each nonzero local factor of $A_p$. Here are the checks. The coordinate ring is a complete intersection of two curves in a smooth surface, so its local Artin factors are Gorenstein. The projective $K$-coordinates of the tautological column $v$ generate each local factor. Indeed if the full rank-one locus is finite, at any fixed support $z$ at least one defining equation in $\gamma$ is a nonzero linear form there. Otherwise all $(z,\gamma)$ belong to the locus. Solving this equation on an affine chart expresses the parameter in terms of the column coordinates, also on the local scheme. The coordinate $x$ in the frame of the plane bundle is then recovered from $v$. One may normalize a fixed $K$-coordinate to one by dividing by a unit. Unit changes rescale $v$, its square, and the corresponding linear row maps and do not change the socle condition.

## 3. The physical lift has generic rank at most five

On the parameter line put $X_\gamma=\{M\in L:M D_\gamma=0\}$ at a general point, and let $X$ denote the saturated kernel bundle. Its rank is six when the plane varies, since a rank drop in the map $L\to O\otimes D_\gamma^*$ requires a pencil member supported on $D_\gamma$. This is possible on only finitely many planes, from the normal rank at least three and the absence of rank-one members. In particular

$$
\deg X\ge-4a .
$$

The inequality allows exceptional fibers. The physical lift from (1) is a regular map

$$
H:X\to\mathcal D\otimes J\otimes\mathcal O(b),
                \qquad V H(M)=D_M\pi(T_\gamma).
$$

Explicitly $H$ contracts the second factor of $C_\gamma$ with the row map $v\mapsto R_{v\otimes\gamma}(M)$. This expression is valid everywhere by the bundle identity.

At $p$ take any local section $M$ of $X$. It kills every column in $\mathcal D$, hence kills the tautological $v$ over $A_p$. The word equation there for $v^2\otimes\gamma$ gives the physical lift

$$
v\otimes R_{v\otimes\gamma}(M).
$$

As $M$ varies, on each local factor this expression lies in a complex space of dimension at most one by the row-module lemma. Applying $\tau$ coordinatewise gives exactly $H(M)\bmod t^{\mu+e}$, since the expression is quadratic in $v$. Therefore the image of $H$ modulo $t^{\mu+e}$ has complex dimension at most two, or at most one if $\mu=0$ by (4).

Suppose $H$ has generic rank six. Its maximal minors vanish at $p$ to order at least

$$
4\mu+5e .                          \tag{5}
$$

Indeed their minimum order is the sum of the six elementary divisor orders. If $\mu>0$, the image bound gives at least $6(\mu+e)-2$. For $\mu=0,\ e>0$ it gives $6e-1$, which also suffices.

The maximal minors together form a section of

$$
(\det X)^*\otimes\bigwedge^6(\mathcal D\otimes J)(6b).
$$

Here the last twist is on the exterior power. Its maximal line summand degree is at most

$$
4a-2a+6b=20a+18-6d .
$$

To see this, split $\mathcal D$ on the projective line into two nonpositive line summands of degrees $-a_1,-a_2$ with $a_1+a_2=a$. In taking six of four copies of each one must take at least two of each. Yet by (3) and (5) the common vanishing has degree at least

$$
4d+5(4a+4-2d)=20a+20-6d .
$$

This exceeds the upper bound, so $H$ has generic rank at most five.

The proof so far applies also when $a=1$, and when $a=0$ under the two additional hypotheses in §1. The remainder of this note treats only $a=2$.

## 4. A fixed support and the two splittings

Assume $a=2$. No nonzero constant covector kills all $D_\gamma$: it would be a section of the annihilator bundle $\mathcal O(-1)^2$. Thus their total span is $K$. The two splittings in §3 give the following possibilities in suitable coordinates.

* In type $(1,1)$ one has $K=U\otimes G,\ D_\gamma=U\otimes\gamma$, with $\dim U=2$. Indeed the four coefficient vectors in the two linear columns must be independent.
* In type $(0,2)$ one has $K=\langle z\rangle\oplus T_0,\ D_\gamma=\langle z,k_\gamma\rangle$, where $k_\gamma$ parametrizes a nonsingular conic in $\mathbb P T_0$. Indeed the three quadratic coefficient vectors modulo $z$ are independent, and components along $z$ may be removed.

In both cases the spaces $D_\gamma\otimes\gamma$ span $\mathcal S$. In type $(1,1)$ their span has dimension $2\cdot3=6$. In type $(0,2)$ it has dimension $2+4=6$ by the binary cubics.

Write $I$ for the support of $\pi(T_\gamma)$ at a general point, $m=|I|$, and $R=\ker a_I|_L$. Since a general $C_\gamma$ is invertible and $M|_{D_\gamma}$ unrestricted, (1) shows

$$
\big\langle[D_M\pi(T_\gamma)]:M\in L,\ \gamma
                         \text{ general}\big\rangle
                      =\big\langle s(O):s\in\mathcal S\big\rangle .
$$

This space has dimension at least fourteen. Indeed the [radial kernel formula](../planes/radial-kernel.md) gives this bound already on $O\otimes E_y$ for one good $y$: its kernel is parametrized by those $h$ with $(h,0),(0,h)\in E_y$, of dimension at most two. Thus, writing $r$ for the generic rank of $H$,

$$
m\ge14+r .                             \tag{6}
$$

The additional $r$ is from physical words $V H(X_\gamma)$ supported on $I$.

We will use the following established length-forty counts. A $j$-space of first matrices, with the second matrix unrestricted, costs at least the indicated number.

$$
\begin{array}{c|rrrrrrr}
 j&2&3&4&5&6&7&8\\ \hline
 \text{cost}&8&12&14&18&20&22&24
\end{array}
$$

Use the [rectangular appendix](../rectangles/rectangle-bounds.md) §§1–3 and the [additional bounds](../pencil/rows.md) §1, which also give cost at least 28 for ten dimensions in four by three. For clarity, the seven- and eight-dimensional estimates apply in any ambient rectangle with at most four rows and columns. Reduce dimensions of the rectangle while preserving the dimension of the space as in the appendix. If the side sum is at least seven, (1) there gives at least 24. Otherwise the only possibilities up to transposition are two by four and three by three, both treated in the additional bounds.

In any slot and on either side the [original-label caps](../rectangles/rectangle-bounds.md) §5 allow at most eight on a plane and eighteen on a hyperplane. They allow at most ten and sixteen respectively with projection of rank at most one and two off a plane. We also need that a projection of rank at most one off a hyperplane permits at most 23 labels. If 24 were selected, the zero projection case would contradict the hyperplane cap. For rank one take $s=3,\ a=1$ in (3) of the appendix. The remaining sixteen labels must compute a three-dimensional space of cost at least twelve plus $b$ pivots, so $b\le4$. The selected labels must then compute a space of dimension at least $12-b\ge8$ plus one pivot, requiring at least $24+1$ terms. This proves the complementary three-plus-one count.

We have $R\cap X_\gamma=\ker H_\gamma$ at a general point, so this intersection has dimension $6-r>0$. If $r=0$, in type $(1,1)$ the sum of two general $X_\gamma$'s has dimension twelve, since the two general planes are disjoint. In type $(0,2)$ it is the whole ten-dimensional $L_z$. Indeed two general conic points span a general line in the projective plane, so the intersection of those $X_\gamma$'s consists of the radial matrices at a general covector annihilating $z$. There are exactly two radial dimensions, since the locus of dependent anchor values in $\mathbb P K^*$ has dimension at most one. With $r=0$, this sum is contained in $R$, which must be computed by at most $38-m\le24$ terms. Even in the twelve-dimensional case it costs more, since deleting four independent first forms still leaves an eight-space costing at least 24.

We therefore have $r>0$. Let $T_I\subset K$ be the total column span of all physical matrices whose $V$-words are supported on $I$. Then $R$ kills $T_I$ by the multiplication identity. In particular $T_I$ is proper, and $H_\gamma$ has all its columns in $D_\gamma\cap T_I$. If $T_I$ were a hyperplane then $T_I+D_\gamma=K$ for general $\gamma$, forcing $R\cap X_\gamma=0$. Consequently $\dim T_I\le2$.

## 5. Disjoint general planes

In type $(1,1)$ no fixed line is in every $D_\gamma$. Thus $T_I$ has dimension two, and the lines $z_\gamma=T_I\cap D_\gamma$ vary. We have $H_\gamma(X_\gamma)=z_\gamma\otimes J_\gamma$ with $\dim J_\gamma=r\le4$. The space $R\cap X_\gamma$ consists of matrices killing the hyperplane $T_I+D_\gamma$. Its normal $y_\gamma$ varies since the $D_\gamma$'s span $K$. Therefore $6-r=\dim(R\cap X_\gamma)\le3$, since equality to four would require $Ay_\gamma=Ny_\gamma=0$ for a varying line and the general anchor has rank at least three.

Two general spaces $R\cap X_\gamma$ are disjoint because their normals differ, giving $\dim R\ge 2(6-r)$. Every second read outside $I$ kills two general spaces $z_\gamma\otimes J_\gamma$, a total of $2r$ dimensions in $T_I\otimes J$. Thus the outside second reads project to at most $8-2r$ dimensions off the plane $T_I^\perp$. When $r=4$, there are at most eight such terms, insufficient for $\dim R\ge4$. When $r=3$, there are at most sixteen, insufficient for $\dim R\ge6$. This excludes type $(1,1)$.

## 6. Planes with a common line

In type $(0,2)$, the only possible general intersection $T_I\cap D_\gamma$ is the line $z$: otherwise the projection of $T_I$ modulo $z$ would contain the conic. Hence

$$
H_\gamma(X_\gamma)=z\otimes J_\gamma,\qquad
                         \dim J_\gamma=r\le4,\qquad R\subset L_z.
$$

Write $q=\dim R k_\gamma$ at a general point and $g=\operatorname{rank}a_I|_{L_z}$. We have

$$
\dim R=6-r+q,\qquad g=4+r-q .                    \tag{7}
$$

In particular $q>0$ since $R\ne0$ and the $k_\gamma$'s span $T_0$.

Write the matrix $C_\gamma$ in the basis $z,k_\gamma$ of $D_\gamma$ with second row $(\beta_\gamma,\chi_\gamma)$. From (1) we have

$$
s'_\gamma(Rk_\gamma)=0,\qquad
       s'_\gamma=(\beta_\gamma z+\chi_\gamma k_\gamma)\otimes\gamma .
$$

Indeed $\pi(T_\gamma)$ is supported on $I$ and every element of $R$ kills $z$. If $\chi_\gamma$ were generically nonzero, the lines $\beta_\gamma z+\chi_\gamma k_\gamma$ would vary. For general $\gamma$ the hyperplane of covectors annihilating that line meets the good open set of radial parameters, since only finitely many hyperplanes can be in its complement. At such a good $y$ we have $s'_\gamma\in E_y=\ker(yP)$. Every nonzero member of $E_y$ is injective on $O$, by the radial kernel formula. This contradicts $q>0$.

Thus $\chi_\gamma=0$ and $\beta_\gamma\ne0$ generally. Write $s_\gamma=z\otimes\gamma$. Then

$$
R k_\gamma\subset\ker s_\gamma.          \tag{8}
$$

In particular $q\le3$. Moreover

$$
R_{s_\gamma}|_{L_z}=0 .                 \tag{9}
$$

In fact choose $0\ne a\in\ker s_\gamma$ and write $F(a,s_\gamma)=V(B)$. Equation (2) on $L_z$ gives $MB=a\otimes R_{s_\gamma}(M)$. But every nonzero column modulo $z$ has evaluation rank at least two on $L_z$, because $L_z$ has codimension two in a four-by-three rectangle. Hence $B$ has all columns on $z$, proving (9) for general $\gamma$ and then for all $\gamma$.

For later use note two further counts. Prescribing $Mz$ and then adjusting by $L_z$ to annul $g$ independent first forms in $I$ gives

$$
m\ge4r+g ,                          \tag{10}
$$

by multiplication on $z\otimes J_\gamma$ for one fixed general $\gamma$. Also let $b_0$ denote the rank on $z\otimes J$ of the outside second reads. They can be canceled in that many coordinates when multiplying on $R$. If $b_0=0$, all of $V(z\otimes J)$ is supported on $I$ and (10) improves to $m\ge16+g$.

## 7. The symmetric pencil on the outer space

By (9) write $R_{s_\gamma}(M)=h_\gamma(Mz)$ and put

$$
\begin{split}
  F^\circ_\gamma(a)&=F(a,s_\gamma)+V(z\otimes h_\gamma(a)),\\
  \Phi_\gamma(x,a)&=\psi_\gamma(x,a)+a\otimes h_\gamma(x)
                                             +x\otimes h_\gamma(a).
 \end{split}
$$

This is a linear pencil of symmetric bilinear maps to $O\otimes J$ and

$$
WD_M F^\circ_\gamma(a)=\Phi_\gamma(Mz,a).
$$

The joint map $u\mapsto(M\mapsto WD_Mu)$ is injective: its kernel is in $V$ by the simultaneous-kernel hypothesis $n=12$ at any one good radial pair, and no nonzero physical input is killed by all $L$.

For $a\in\ker s_\gamma$, the word $F^\circ_\gamma(a)$ is physical and the corresponding matrix has columns on $z$, by the proof of (9). Thus $\Phi_\gamma(x,a)=x\otimes j_a$ for some row $j_a$. If the kernel has dimension at least two, symmetry for independent $a,a'$ in the kernel gives $j_a=j_{a'}=0$. Conversely $\Phi_\gamma(-,a)=0$ implies $s_\gamma(a)=0$ by joint injectivity. In this situation the radical of $\Phi_\gamma$ is exactly $\ker s_\gamma$. Also members of the span of all $F^\circ_\gamma(a)$ are detected by $\operatorname{Hom}(O,O\otimes J)$, and their physical members correspond exactly to maps $x\mapsto x\otimes j$.

We record the small-rank consequence for $q\ge2$. Let $\mathcal A\subset O^*\otimes\mathcal O$ be the saturated bundle of the annihilators of these radicals. It has rank one or two by (8), and
$\Phi$ is a section of $\operatorname{Sym}^2\mathcal A(1)\otimes O\otimes J$. Here and below the line twist applies to the symmetric square. For rank one this forces $\deg\mathcal A=0$. For rank two, some fixed scalar component of $\Phi$ has generic rank two. Otherwise all scalar combinations give quadratic forms of rank at most one on the two-space, so their linear span is at most one-dimensional with a common radical, impossible. Taking the determinant of that component gives $2\deg\mathcal A+2\ge0$.

If $\mathcal A$ is constant, equivalently the kernel of $s_\gamma$ is constant generally, then (8) puts every image of $R$ in this same fixed subspace, since the conic spans. Otherwise the bundle has splitting $\mathcal O\oplus\mathcal O(-1)$. In particular $q=2$, with

$$
\mathcal A_\gamma=\langle c,d_\gamma\rangle,\qquad
 d_\gamma=\gamma_0 d_0+\gamma_1 d_1,\qquad
             c,d_0,d_1\ \text{independent}.
$$

The independence follows from saturation. In these coordinates

$$
\Phi_\gamma(x,a)=c(x)c(a)Z_\gamma+
           \big(c(x)d_\gamma(a)+c(a)d_\gamma(x)\big)Z             \tag{11}
$$

for fixed nonzero $Z\in O\otimes J$ and linear $Z_\gamma$. Indeed the summand with two $\mathcal O(-1)$-factors has no section, and rank two rules out $Z=0$.

## 8. Excluding a common radical hyperplane

If $\Phi_\gamma(x,a)=c(x)c(a)Z_\gamma$ for fixed $c\ne0$, the universal corrections can be removed for $a\in B_0=\ker c$. More precisely for $s=\sum_j k_j\otimes\gamma_j$ put

$$
F'(a,s)=F(a,s)+
                                  V\Big(\sum_j k_j\otimes h_{\gamma_j}(a)\Big).
$$

Then (2) gives $WD_M F'(a,s)\in a\otimes J$ for $a\in B_0$. This construction is linear in $s$.

Fix one good $y$ with $P_y=\{x:xy\in L\}$ not contained in $B_0$. Such $y$ exist because the general radial matrices span $L$, by [the simultaneous system](../core/universal-system.md) §2. The radial kernel formula implies injectivity of $F'$ on $B_0\otimes E_y$ even modulo $V$: every nonzero relation on $O\otimes E_y$ uses the whole $P_y$ in its first factor. Thus for $B$ a general plane in $B_0$, the spaces $F'(B\otimes E_y)$ and $F'(B_0\otimes E_y)$ have dimension eight and twelve. Also $L_B=\{M\in L:\operatorname{im}M\subset B\}$ has dimension six and $L\to\operatorname{Hom}(K,O/B)$ is onto, as only finitely many rank-two pencil members need be avoided.

The eight word coordinates and six first coordinates can be selected as disjoint bases. Otherwise by the [disjoint coordinate criterion](../quadrics/disjoint.md) there is a label set $T$ supporting $p>0$ dimensions of $F'(B\otimes E_y)$ and $j>0$ dimensions of first reads on $L_B$, with $|T|\le p+j-1$. Take $T,p,j$ fixed for general $B$. The matrices in all of $L$ with first support in $T$ have dimension at least $j+1$, since no nonzero image space lies in every such $B$.

If $j\ge2$, multiplication on those matrices costs at least $12+j-2>p+j-1$ by restricting to a three-space. If $j=1$ then $8\le|T|\le p\le8$, so the eight-space is entirely supported on $T$ for general $B$. Their span is the twelve-space, also impossible.

Take output tests annihilating $B\otimes J$. The eight words supply relations on the products of the first reads with these tests evaluated on the outputs. Eliminate the eight chosen positions and use $L_B$ to annul the other six when lifting arbitrary first matrices modulo $B$. Thus $38-8-6=24$ terms compute a complete four-by-two times two-by-four product after cyclic permutation, contradicting the [lower bound 26](../rectangles/sources.md). This excludes the common radical hyperplane.

## 9. Finishing the common-line case

The evaluation rank $q$ in (7) gives $\dim R\le3q$, by taking three independent conic points. When $q=1$ this forces $r=4,\ \dim R=3$. The line bundle of evaluation images $Rk_\gamma$ in $O$ is then constant. Indeed the three-dimensional space of quadratic polynomial sections $\gamma\mapsto M k_\gamma$ for $M\in R$ is contained in this saturated line bundle twisted by two. Its degree before twisting must be zero. Thus $R=x\otimes T_0^*$ for some $x\ne0$. By (7), (10) we have $m\ge23$. The $m+2$ original first forms on $I$ and the anchors vanish on this space, so have rank at most one on $x\otimes K^*$, contrary to the complementary three-plus-one count.

If $q=3$ then §7 gives the common radical hyperplane excluded by §8. Let $q=2$. Again the common hyperplane is excluded, leaving either a fixed plane of radicals or the varying planes in (11).

### A fixed radical plane

Here $R\subset\operatorname{Hom}(T_0,B)$ with $\dim B=2$, so $r\ge2$. For $r=2$ it is the full six-space of cost at least twenty. There are at most $38-16=22$ outside labels by (6). With at least twenty present, three projected output pivots off $B\otimes J$ can be eliminated by the sixteen-label cap, a contradiction.

For $r=3$ the five-space costs at least eighteen, with at most 21 outside labels by (6). If $b_0=0$, the end of §6 gives $m\ge21$, already impossible. Otherwise eliminate one second read by a correction on $z\otimes J$. At least eighteen remaining labels would be needed, so there are three more output pivots, leaving at most seventeen.

For $r=4$, (7), (10) give $g=6,\ m\ge22$ and hence at most sixteen outside labels. The four-dimensional space $R$ has images in a fixed plane. The cost is at least fourteen. The outside labels therefore project to at least two dimensions off this plane by the ten-label cap in §4. After two output pivots there must be exactly fourteen terms. If $R$ has no common kernel on $T_0$, every $x\in B\setminus0$ has a nonzero $xy\in R$ by intersection in the two-by-three rectangle. For general $x$ the active outputs on this restriction span eight dimensions, since they contain $x\otimes J$ and only finitely many active sets occur. All second reads in this fourteen-term formula have joint rank twelve by absence of a common kernel. Thus the rank-four map at $xy$ has rank at least $8+12-14>4$ by the matrix-product rank inequality. This leaves only a complete two-by-two rectangle in $R$, with a two-dimensional common kernel on $K$. Among the sixteen outside labels choose two output pivots as before. One independent second pivot using this common kernel remains available among the other fourteen, since otherwise all those second reads would lie on one plane. These three eliminations leave at most thirteen terms, impossible.

### Varying radical planes

In (11) let $B_0=\ker c$, and let $x$ span $\langle c,d_0,d_1\rangle^\perp$. All images of $R$ lie in $B_0$. Their projections off $x$ form a space of dimension at most two. In fact the vector polynomials $\gamma\mapsto M k_\gamma\bmod x$ lie in the kernel line of $d_\gamma$ on $B_0/x$. This line is parametrized by two independent linear forms, so each polynomial of degree two is a linear multiple of that parametrization. In particular $\dim R\le3+2=5$ and $r\ge3$.

If the projected space is nonzero its total image spans $B_0/x$, so the space of matrices in $R$ supported on $x$ can be computed with at least eight fewer terms. Indeed choose eight independent output projections off $x\otimes J$ within $B_0\otimes J$, using any projection of the output to $B_0$ if necessary. On restricting the first matrix to the kernel of the projection off $x$, the corresponding output tests give relations allowing the eight eliminations.

At $r=3$ the space $R$ has dimension five. It contains all three dimensions on $x$ and the projected space has dimension two. Thus the cost on $R$ is at least $8+12=20$. By (6) at most 21 outside labels remain. If $b_0=0$, we have $m\ge21$ by §6, already impossible. If $b_0>0$, one second read can be eliminated. Any twenty labels left permit an output pivot using the fixed hyperplane $B_0$, by the eighteen-label cap.

Finally suppose $r=4$. Now $\dim R=4$, so it has at least two dimensions on $x$ and nonzero projection off $x$. Its cost is at least $8+8=16$. We obtain a stricter inside count as follows. Write

$$
U=\big\langle D_M\pi(T_\gamma):
                                      M\in L_z,\ \gamma\text{ general}\big\rangle .
$$

It contains $V(z\otimes J)$ by the rank-four hypothesis on $H(X_\gamma)$. Its image in $Q$ is the span of the $s_\gamma(O)$, since $Mz=0,\ \chi_\gamma=0,\ \beta_\gamma\ne0$ and $Mk_\gamma$ can be arbitrary on $L_z$. This image has dimension three. Indeed by (11) the maps $x'\mapsto\Phi_\gamma(x',a)$ span

$$
c Z,\qquad d_0 Z+c Z_0,\qquad d_1 Z+c Z_1,
                       \qquad Z_\gamma=\gamma_0 Z_0+\gamma_1 Z_1 .
$$

They are independent since $c,d_0,d_1$ are independent and $Z\ne0$. All three vanish at the same nonzero $x$, so no nonzero combination is the map $x'\mapsto x'\otimes j$. The identification after (9) therefore keeps their independence in $Q$. We have proved $\dim U\ge7$.

For $M,N\in L_z$, the quadratic word identity of [the simultaneous system](../core/universal-system.md) §3 gives

$$
W D_N D_M\pi(T_\gamma)=0 .
$$

Indeed $T_\gamma$ has outer symmetric factors of types $z^2,z\odot k_\gamma$, so each symmetric correction vanishes. Its row term vanishes as well, since the only first factor other than $z$ is paired with $s_\gamma$ and (9) applies. This proves $WD_N U=0$ for every $N\in L_z$.

A general $D_N$ with $N\in L_z$ is injective on $U$, since every label whose first form vanishes identically on $L_z$ is already zero throughout $U$. All these words are supported on $I$. The output map on $I$ has rank sixteen by multiplication on $z\otimes J$. Thus $m\ge16+7=23$, leaving at most fifteen outside labels, less than the required sixteen. This concludes the proof.

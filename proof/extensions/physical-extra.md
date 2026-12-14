# A physical multiplier is impossible when $f=e+1$

**Theorem.** Let an exact complex length-40 formula for multiplication of four-by-four matrices have an eligible full-column first pencil with 38 active labels. Use the parameters of [the endpoint setup](../pencil/radial.md). Assume $f=e+1$ and either $n=12,\ e=4,5$, or $n=13,\ e=3,4$. There is no nonzero word $u$ at a general two-plane $D$ with

$$
D_M u\in V(D\otimes J)\quad\text{for all }M\in X_D,
                    \qquad X_D=\{M\in L:MD=0\}.
$$

In particular the $n=12$ parameters in this statement are impossible, including the case $e=4,r=2$. For $n=13$ every nonzero plane multiplier at the general flag must use the extra quotient. The remaining argument for those tuples is in [the one-extra-word proof](case13.md).

## 1. General flags and the physical hypothesis

Use four-spaces $K,O,J$, a first input $M:K\to O$, a second input $B\in K\otimes J$ and the product in $O\otimes J$. Let $A,N:K^*\to O^*$ span the first pencil, which has normal rank at least three, no nonzero member of rank one, and full combined image. Put $L=\langle A,N\rangle^\perp$. On the active labels the identity is

$$
W D_M V(B)=MB\quad(M\in L),\qquad
              D_M=\operatorname{diag}(a_i(M)).
$$

Write $a(M)$ for the vector of first reads, $V_i$ for the second reads, and $W_i$ for the output matrices. The physical second evaluation $V$ is injective, since multiplication by $M\in L$ on any nonzero column fills $O$ by the pencil condition.

At general $Y=\ker y$, $P_y=\{xy^t\in L\}$ has dimension two, and $L\to\operatorname{Hom}(Y,O)$ is onto. For a general basis $M_1,M_2$ of $P_y$ the radial diagonals are invertible on the active labels. Put

$$
\begin{split}
 N_y&=\ker W D_{M_1}\cap\ker W D_{M_2},\\
 F&=\{u\in\mathbb C^{38}:D_{M_j}u=V(B_j(u)),\
                       B_j(u)\in Y\otimes J,\ j=1,2\}.
 \end{split}
$$

Thus $\dim N_y=n$ and $\dim F=f$. Identify $F$ with the space of paired inputs $(B_1,B_2)$, whose rows together span $E\subset J\oplus J$ of dimension $e$. Then $F\subset Y\otimes E$. For $D=\ker(b:Y\to\mathbb C)$ write $X=X_D$ and

$$
U_b=F\cap(D\otimes E).
$$

This is the kernel of contraction $F\to E$ with $b$, so is nonzero. Every nonzero member has joint columns exactly $D$ by [the absence of pure pairs at $n\le13$](../pencil/pure.md). We have $\dim X=6$, and $M|_Y=s b^t$ on $X$ with $s\in O$ arbitrary.

For $v\in U_b,\ M\in X$, the word $D_Mv$ belongs to $N_y$ by commuting the diagonals and using $MB_j(v)=0$. The latter space contains $V(Y\otimes J)$ of dimension twelve. If $n=12$, write $D_Mv=V(H^v(M))$ on all of $X$. If $n=13$, this is possible on a five-space $X'\subset X$ containing $P_y$, because the extra quotient has dimension one. On either domain $H^v(M)\in Y\otimes J$ actually has columns in $D$. Indeed exchange gives $M H^v(M')=M'H^v(M)$, and the possible $s$'s span at least three dimensions. Taking two independent ones kills the $b$-rows of both matrices, and a zero $s$ also gives zero $b$-row by comparison. In particular for $n=12$ all plane multipliers are physical.

Suppose that a nonzero physical multiplier exists at general $D$. This is a linear system intrinsic to $D$, independent of $Y$. We may select a rational nonzero solution by elimination, and it belongs to $U_b$ at every general flag above $D$. We will prove that this assumption gives a contradiction.

## 2. Moving planes and squares at divisors

We work at a general $D$ or the general point of an irreducible divisor of $\operatorname{Gr}(2,K)$ whose flags meet general $Y$. These loci suffice to control all curves of normals at fixed general $Y$. Indeed a family with a curve at general $Y$ has flag dimension at least four, and its projection to the plane Grassmannian has dimension at least three because each $D$ lies in a one-dimensional family of $Y$'s. If the projection is dominant one must allow $D$ general with a special $Y$ through it, still satisfying the open conditions on $Y$ itself. For any three-dimensional image, a general plane in that image occurs with general $Y$ through it. These dimension arguments apply on irreducible components of the relevant incidence sets, which are defined by linear systems and minors.

For any label set $I$, let $K_I$ be the span of columns of all physical second inputs with $V(B)$ supported on $I$. For $0\ne v\in U_b$ take $I=\operatorname{supp}v$. The two radial inputs give $D\subset K_I$. A fixed proper subspace contains a family of planes of dimension at most two, and the list of $K_I$'s is finite. Thus $K_I=K$ at the points in question. Consequently $M\mapsto D_Mv$ is injective on $X$, since a kernel element kills all of $K_I$ by exact multiplication. We call this faithfulness.

At a divisor take a regular nonzero representative $u$ of our chosen rational physical line by clearing denominators and common factors in an affine Grassmann chart. The defining identities continue to hold, so

$$
D_Mu=V H(M),\qquad H(M)\in D\otimes J
                                    \quad(M\in X).                \tag{1}
$$

The map $H$ is injective there and at the generic plane by faithfulness. We give the [moving-plane argument](../pencil/planes.md) also at those divisor points. For every tangent $T:D\to K/D$, extend $M$ in its varying six-space, with $\dot M|_D=-\bar M T$, where $\bar M:K/D\to O$ is induced by $M$. Differentiate $W D_M^2 u=0$ to obtain

$$
W D_M^2\dot u=2\bar M T H(M).
$$

Therefore the squares $a_i|_X^2$ of the 38 active reads span the entire 21-dimensional $\operatorname{Sym}^2 X^*$. In fact, taking matrix units for $T$ gives all products of an entry of $\bar M$ and an entry of $H(M)$, and each set of coordinate forms spans $X^*$. At the generic point the same statement holds on just the generic support of $u$, since $\dot u$ vanishes outside it. At divisors we only claim the statement on all active labels.

## 3. A count for missing labels

We use the [eight-label support-plane cap](../rectangles/rectangle-bounds.md) and the [inner-dimension-two bound of 26](../rectangles/sources.md). Suppose a fixed collection of original second reads restricts to rank at most two on $D\otimes J$ for a family of planes $D$ of dimension at least three. We claim it has at most nine labels.

Take an irreducible family of dimension at least three. It has two complementary general planes. Otherwise the pairwise intersecting planes would all contain a fixed line or lie in a fixed hyperplane, each a family of dimension at most two. This follows by fixing two intersecting planes and applying irreducibility to the two alternatives for a third. Write $\mathcal B\subset K^*\otimes J^*$ for the span of the selected reads. Restriction to a complementary pair gives $m:=\dim\mathcal B\le4$.

If $m=4$, the kernels of restriction at general $D$ have dimension exactly two by the complementary pair. Consider the incidence of $(D,[q])$ with $q$ in this kernel. Over a dense open set it is a projective line bundle of dimension at least four. A rank-two $q:K\to J^*$ determines the only possible $D=\ker q$, so that part has dimension at most three. Higher ranks cannot occur. Hence the entire general kernel consists of matrices of rank at most one. Each such two-space has a common factor on one side, by adding two independent rank-one matrices. The same side works on a dense open subset, since the two conditions are closed. Two complementary planes give two such kernels in direct sum, spanning $\mathcal B$. Thus all selected reads have common support of dimension at most two on one side, allowing at most eight labels.

Suppose $m\le3$ and at least ten labels were selected. For a general $D$ in the **whole** Grassmannian, restriction of $\mathcal B$ to $D\otimes J$ must be injective. Otherwise the incidence of nonzero projective kernel elements would have dimension at least four. The rank-two part has dimension at most two and each projective rank-one element allows only a two-dimensional family of $D$'s. Thus $m=3$ and all of $\mathcal B$ has rank at most one, violating the support-plane cap again.

For such a general $D$, $\mathcal B^\perp\to(K/D)\otimes J$ is onto, with kernel of dimension $8-m\ge5$. At most 30 original labels remain on $\mathcal B^\perp$. Their second reads separate that kernel because the full formula separates all second inputs. Restrict the original first inputs to arbitrary maps killing $D$, and use the free kernel variables in the second input to cancel at least five further reads. This computes the complete inner-dimension-two product in at most 25 terms, impossible. The claim follows. This count only concerns original labels and does not require a general twelve-dimensional input estimate.

We also record the rank-at-most-one version used below. If a set of active second reads restricts to rank at most one on $D\otimes J$ over a family of dimension at least three, there are at most five of them. A single fixed nonzero read cannot vanish there. Two nonproportional reads whose restrictions become proportional would have a pencil member killing $D$. Rank two gives just one plane per member, and rank one a two-dimensional family. The pencil must therefore consist entirely of rank-one maps. It must have a common image line in $J^*$, since a common defining covector on $K$ would give independent restrictions. This yields the [five-label cap](../pencil/rectangle32.md), also if all reads are proportional of rank one. Proportional reads of higher rank have multiplicity at most two by [the inactive-term argument](../pencil/forty.md).

## 4. No second multiplier, even along a curve

If an independent $v\in U_b$ exists, take its five-space $X'$ from §1, shrinking to dimension five if necessary. Write

$$
a=\dim\big(H(X)+H^v(X')\big),\qquad k=11-a .
$$

Here $a=6,7,8$, since both spaces lie in $D\otimes J$. The $k$-dimensional intersection gives injections $P,T:\mathbb C^k\to X$, with $T$ landing in $X'$, such that

$$
D_{Ps}u=D_{Ts}v.
$$

Every nontrivial pencil combination of $P,T$ is injective by faithfulness of every nonzero combination of the two multipliers. For skew $J_0$, the tensors $P J_0 T^t-T J_0 P^t$ give $\binom{k}{2}$ independent quadratics vanishing on the first reads of the union of the two supports. Indeed the two rows induced by any of those reads are dependent. If $P J_0 T^t=T J_0 P^t$, its image would be both $P(\operatorname{im}J_0)$ and $T(\operatorname{im}J_0)$. A nonzero such image would give two isomorphisms from the same source to the same target, some nonzero pencil combination singular over $\mathbb C$. This proves the independence.

Every missed active label annihilates $H(X)+H^v(X')$ in its second read. Fix the union of supports on a dense family by the finite number of choices. The missed second reads restrict to rank at most $8-a$ on $D\otimes J$. At $a=8$ there are none, at $a=7$ at most five, and at $a=6$ at most nine, by §3. The counts of independent quadratics in these three cases are respectively three, six and ten. Adding one vanishing condition for each missed label always leaves a nonzero quadratic vanishing on all 38. This contradicts §2. Thus at a general $Y$ the plane multipliers form a line generically and along the general point of every irreducible curve in $b$.

## 5. Degrees and total row dimension

Contraction with $b$ on the paired space $F$ is given by an $e$-by-$(e+1)$ matrix of linear forms. By §4 its signed maximal minors have no common factor. Under the fixed embedding $F\to\mathbb C^{38}$ they give a homogeneous polynomial word $u=(u_i)$ of degree $e$, primitive in the same sense. At general $b$ this is the physical line, so (1) holds with this representative and continues by polynomial identities. Denote its generic support by $\mathcal A$.

Use the two constant radial matrices $M_1,M_2$, and four matrices $M_3,\ldots,M_6$ lifting $s b^t$ from $Y$ through a fixed linear section, as $s$ runs over a basis of $O$. These are a frame of $X$ at every nonzero $b$ with degrees

$$
\delta_1=\delta_2=0,\qquad
                   \delta_3=\cdots=\delta_6=1.
$$

Via a fixed left inverse of $V$, the matrices $H_l=H(M_l)$ have degrees $e+\delta_l$. They are independent at the general point of every curve, since the polynomial word is primitive and faithfulness holds there.

Their general total row dimension is at least three. If exactly three, they span $D\otimes J_3(b)$ for a three-space $J_3(b)$. Restrict to a general projective line of $b$'s, on which the six matrices stay independent everywhere. Their Plücker coordinates have no common zero and degree $6e+4$. In the proposed tensor product the degree would instead be $3+2\deg J_3$, since $D$ has Plücker degree one and

$$
\det(D\otimes J_3)=(\det D)^3\otimes(\det J_3)^2.
$$

Here and below a degree of a varying space is the degree of its projective Plücker map, extended on a projective line by removing common factors. The two degrees have opposite parity. Hence the total row span at a general point is $J$.

## 6. Completing a basis of the output kernel

Write $\odot$ for coordinatewise product. Let $\Lambda$ have as its 21 columns the products $a(M_l)\odot a(M_j)$ restricted to $\mathcal A$, for $l\le j$. Their degrees $0,1,2$ have multiplicities $3,8,10$, with sum 28. By §2 they are independent over the function field. They belong to the kernel of

$$
Z=W_{\mathcal A}\operatorname{diag}(u|_{\mathcal A})
$$

by (1) and $M_l H_j=0$. This map has rank 16, since using arbitrary $M'\in L$ in place of $M_l$ gives $M'H_j$ and these products span $O\otimes J$. Thus $|\mathcal A|\ge37$, as needed for the pole estimate with $G$ empty.

If $|\mathcal A|=37$, the 21 columns already form a kernel basis. Otherwise we supply one more column by the following adjugate construction, which also works for a quotient of the output. Choose four independent rows $r_a=\eta_a H_{l_a}$ among the six matrices, in fixed coordinates of $Y$, with $\eta_a\in Y^*$. Stack these rows as the matrix $R$. Write

$$
d_0=\det R,\qquad m=4e+\sum_{a=1}^4\delta_{l_a}
                                      \le4e+4 .
$$

For each label $i\in\mathcal A$, put

$$
\begin{split}
    [z_{i1}\ \cdots\ z_{i4}]&=u_i W_i\operatorname{adj}(R),\\
    N_{ia}|_Y&=z_{ia}\eta_a,\qquad N_{ia}\in L,\\
    P_i&=d_0\mathbf e_i-\sum_{a=1}^4
             (a(N_{ia})\odot a(M_{l_a}))|_{\mathcal A}.
 \end{split}                                                        \tag{2}
$$

The lifts $N_{ia}$ use a fixed linear section of restriction to $Y$. Each $z_{ia}\in O$ has degree $m-\delta_{l_a}$, so $P_i$ is homogeneous of degree $m$. By (1), applying $Z$ to each correction product gives $N_{ia}H_{l_a}=z_{ia}r_a$. Hence $ZP_i=0$. For any $v\in\ker Z$, all corrections in $\sum v_i P_i$ cancel by linearity in $u_i W_i$, giving $d_0v$. The columns therefore span the whole kernel. For the 38-label case choose a single $P_i$ completing the square columns to a basis.

For later use, suppose the product identities hold only modulo $\operatorname{im}W_G$, with $Z=W'_{\mathcal A}\operatorname{diag}(u|_{\mathcal A})$ for the quotient synthesis $W'$. Then (2) uses, in place of $W_i$, a lift of $W'_i$ through **one fixed linear section** of the output quotient. The identity $ZP_i=0$ follows in the quotient, while the corrections for any $v\in\ker Z$ still cancel exactly in the original vector space, by linearity of that section.

## 7. Contradiction

For the physical word the wedge of the kernel basis just constructed has degree $d\le28+4e+4$. Apply [the complementary-minor pole estimate](row-poles.md) with no group $G$, so $k=16$. All its hypotheses were checked above. It gives

$$
16e\le28+4e+4+9(e-3)=13e+5 .
$$

This is impossible for $e\ge3$. Thus a physical multiplier at the general plane is excluded, proving the theorem.

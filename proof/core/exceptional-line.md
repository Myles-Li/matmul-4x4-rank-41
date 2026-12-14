# The exceptional inner line and the rank of a supported lift

We work over the complex numbers at exact length forty. Use the [eligible pencil](../pencil/selection.md) on the first factor, with the 38 active labels on its annihilator $L\subset\operatorname{Hom}(K,O)$. Write $W D_M V(B)=MB$ for $M\in L$, with $B\in K\otimes J$ and $\dim K=\dim O=\dim J=4$. At label $i$ the first form is $a_i$, and $a_I$ denotes their joint evaluation on a set $I$. The anchors have no nonzero rank-one linear combination. In particular $M\mapsto Mz$ is onto $O$ on $L$ for every $0\ne z\in K$.

We analyze the possible loss of injectivity in the [plane through a general inner point](../planes/point-plane.md). Fix $0\ne z\in K$, let $k$ be general, and write

$$
D=\langle z,k\rangle,\quad T=K/\langle z\rangle,\quad
 L_z=\{M\in L:Mz=0\},\quad X=\{M\in L_z:Mk=0\}.
$$

Thus $\dim L_z=10,\ \dim X=6$. Indeed the two constraints on matrices killing $D$ are independent at general $k$. A dependence would require one of the finitely many rank-two pencil members to be supported on $D$. We use $k$ also for the point it gives in $T$.

Suppose there is a word $u$ with

$$
D_M u=V(z\otimes h(M))\quad(M\in X)
$$

for a linear $h:X\to J$. We may hold its support $I$ fixed on a dense open set, since there are only finitely many possibilities and the incidence conditions are constructible. Put

$$
r=\operatorname{rank} h,\quad R=\ker(a_I|_{L_z}),\quad
 g=10-\dim R,\quad q=\dim Rk,\quad m=|I|.
$$

The injectivity of $V$ and the support condition give

$$
r=\operatorname{rank}(a_I|_X)=g-4+q.                     \tag{1}
$$

The claim of §2 is $r\le3$. In particular, the same proof works for any $I$ supporting $V(z\otimes J)$ with $\operatorname{rank}(a_I|_X)=4$, whether or not $u$ is specified.

## 1. Two elementary facts about evaluation

For a matrix space $R\subset\operatorname{Hom}(T,O)$, choose a general $k$ where $\dim Rk$ is maximal. Then $M\in R,\ Mk=0$ implies $\operatorname{im} M\subset Rk$. Indeed, locally lift $M$ to a section of the constant-rank kernel and differentiate the evaluation equation in each direction.

If $\dim Rk=1$ generally and $\dim R\ge2$, all images are in a fixed line. This follows from the rank-one space of evaluations $T\to\operatorname{Hom}(R,O)$, since a common kernel of codimension one in $R$ is impossible.

Suppose $\dim T=3$, $\dim R\ge4$ and $q=2$. Then either the images lie in a fixed plane, or $\dim R=4$ and $R$ contains $c\otimes T^*$ for some $c\ne0$. Here are details.

* Two general planes $Rk,Rl$ cannot be disjoint. Otherwise the evaluation kernels at $k,l$ have disjoint image spaces by the first fact, so intersect trivially. Dimension forces $\dim R=4$, with the two kernels complementary. Their evaluations at a general third point are nonzero and disjoint, so each has dimension one. This contradicts the fact that the second kernel alone has two-dimensional evaluation at $k$.
* A pairwise incident family of two-planes either has a common line or lies in a three-space. Indeed, take two distinct members and their sum. A member extending outside their sum must meet both in their common line. Every member inside the sum meets this outside member in the same line.
* In the common-line case project modulo that line. If the planes vary, the projected evaluations have rank one and their images vary. The preceding rank-one argument gives projected space of matrices of dimension one. Thus the kernel of the projection has dimension at least three and equals $c\otimes T^*$ for a generator $c$ of the line.
* In a fixed three-space $H$, take the varying normal $\eta(k)\in H^*$ to $Rk$, expressed using homogeneous polynomial coordinates. If the planes have no common line, the three components are linearly independent. Their products by the three linear coordinates of $k$ span at least six dimensions. Indeed echelonize the three polynomials to have distinct leading monomials, in any monomial order. Each leading monomial multiplied by the three variables gives three monomials, and each pair of such triples overlaps in at most one monomial. It follows that $\eta(k)\otimes k$ spans at least six dimensions in the annihilator of $R$ inside $H^*\otimes T$, impossible since $9-\dim R\le5$.

## 2. Excluding four rows

If $r=4$, the support $I$ carries all of $V(z\otimes J)$. Prescribe $Mz$ arbitrarily and correct $M$ by $L_z$ to cancel $g$ independent first reads in $I$. The outputs on the remaining labels must span $O\otimes J$, so

$$
m\ \ge\ 16+g.
$$

On $R$ multiplication only uses the $38-m$ outside labels. We have $g\ge4$ by (1). For $g=4,5$ the outside budget of $18,17$ respectively is impossible by the [six- and five-dimensional lower bounds](../rectangles/rectangle-bounds.md) $20,18$. Also $q=8-g$ and $q\ne0$, since $q=0$ implies $R=0$ although $\dim R=10-g\ge2$.

In the two remaining cases $g=6,7$, no $c\otimes T^*\subset R$ is possible. Otherwise the $m+2\ge24$ original first reads in $I$ and at the anchors vanish on $c\otimes T^*$, so on $c\otimes K^*$ they have rank at most one. This violates the [complementary three-plus-one count](../quadrics/radial12.md). For $g=7$, $q=1,\ \dim R=3$, hence §1 gives exactly such a space. For $g=6$, $q=2,\ \dim R=4$, §1 puts all images in a fixed plane $H\subset O$.

There are at most sixteen outside labels. Their outputs project to at least two dimensions modulo $H\otimes J$ if there are fourteen or more labels, by the [projected plane cap](../rectangles/rectangle-bounds.md). The cost is at least fourteen in any case by the [four-dimensional bound](../rectangles/rectangle-bounds.md). Two such independent output projections may be eliminated using tests annihilating $H\otimes J$. Thus the cost on $R\subset\operatorname{Hom}(T,H)$ is exactly fourteen.

If $R$ has no common kernel on $T$, that cost is at least sixteen. Indeed for every nonzero $x\in H$, $R$ contains a nonzero $xy$, by intersecting dimensions four and three in dimension six. In a length-$b$ formula after projection to $H$, the active outputs at general $x$ span all eight dimensions, since they span $x\otimes J$ and only finitely many spans can occur. All the second reads together separate twelve entries, so their rank on the active set of size $j$ is at least $12-b+j$. Composing the active second reads with the nonzero diagonal and the outputs gives $4\ge8+12-b$.

Consequently $R$ is the full two-by-two rectangle on a quotient of $T$. Return to the at most sixteen original outside labels. Each of the two sets of available corrections has rank at least two, by the same projected plane cap, now on outputs and on second inputs. Here one may add second matrices with columns in the two-dimensional common kernel in $K$, and use output tests killing $H\otimes J$. These corrections are independent, including when used together. Pick any two independent output pivots. There is a second-input pivot outside that pair since otherwise at least twelve original second forms would be on one plane, violating the [eight-label cap](../pencil/selection.md). The three simultaneous eliminations leave at most thirteen labels, a contradiction.

## 3. Counting three rows

Suppose $r=3$. We can discard from $I$ all indices for which $a_i|_X=0$. This does not change $g$. Indeed $X_k+X_l=L_z$ for two general $k,l\in T$, since their intersection consists of the two radial matrices at a general $y$ annihilating $z,k,l$. The restrictions of the two anchors at such a $y$ are independent since their dependence locus in $\mathbb P(K^*)$ has dimension at most one. This last fact follows from the rank-three generic pencil member and the finite number of rank-two members, as in [the incidence argument](../pencil/selection.md). Each of the finitely many reads which vanishes on $X$ at general $k$ therefore vanishes on $L_z$. The argument applies to all $r$.

With this convention $I$ is exactly the active support of $V(z\otimes H)$, for $H=h(X)$ at general $k$. We use the [physical row-plane inequality](../pencil/rows.md), which gives $g>3$. By (1), $q=7-g$. If $q\le1$, §1 gives a contradiction since $\dim R=3+q>3$ for $q=1$, and a nonzero space cannot have $q=0$. Thus $g=4$ or $5$.

The outputs in $I$ span at least $O\otimes H$, and the same first-read elimination as in §2 gives $m\ge12+g$. On $R$, the outside budget is at most $38-m$. When $g=5$, §1 forces all images of $R$ into a fixed plane. The five-dimensional cost is at least eighteen.
By the projected plane cap the eighteen or more outside labels permit at least three output eliminations. Thus there must be exactly 21 of them. One can first eliminate one second read using $z\otimes J$, since at most eighteen of the original second reads can vanish there by the [hyperplane cap](../rectangles/rectangle-bounds.md). The other twenty still permit three output eliminations, leaving seventeen. This excludes $g=5$.

Let $g=4$. We have $m\ge16,\ \dim R=6,\ q=3$. Write $\eta(k)\in O^*$ for a polynomial normal to $Rk$. The annihilator of $R$ in $O^*\otimes T$ has dimension six and contains $\eta(k)\otimes k$ for all general $k$. The components of $\eta$ span at most three dimensions. Otherwise the monomial argument in §1 would give more than six products. To see strictness, among four distinct monomials of the same degree there are two whose triples of multiples are disjoint. Indeed pairwise overlapping triples require all exponent differences to be among the six vectors $e_i-e_j$ for $i\ne j$. From any one monomial the three distinct differences to the rest would then have to pairwise share their positive or their negative index, which is impossible with only three indices.

If $\eta$ varies projectively, then $R$ has full image support, since any fixed nonzero form killing all images would be the normal at every general point. Furthermore, for every $y\in T^*$ there is a nonzero $x$ with $xy\in R$.

* When the normals span three dimensions the products already span the entire six-dimensional annihilator by §1. Its forms all kill a common $x\ne0$.
* When the normals span two dimensions let $P\subset O$ be their common kernel plane. At least five independent constraints vanish on $\operatorname{Hom}(T,P)$ by the same leading monomial argument with two monomials. At most one further constraint is imposed on $P\otimes y$.

Transposing the argument at the end of §2 now gives cost at least $4(4+3-1)=24$, whereas $38-m\le22$. Thus $R$ has all images in a fixed hyperplane.

The outside count is at least twenty by the six-dimensional bound. One can eliminate both an output using this hyperplane and a second read using $z\otimes J$, since at most eighteen labels on either side have the requisite vanishing and the pivots can therefore be chosen distinct. Hence $m=16$.

The sixteen products on $L\times(z\otimes H)$ are linearly independent. Indeed they span the twelve true output coordinates, vanishing on $L_z$, and on $L_z$ four are independent by choosing independent first restrictions with nonzero second factors. Thus every output in $I$ lies in $O\otimes H$. The common kernel of all outside active second reads is exactly $z\otimes H$. To see this, its total column space $C$ has $O^*\otimes C$ contained in the span of the first forms on $I$ and the two anchors, by evaluating multiplication on that kernel. This span has dimension $2+4+g=10$. If $C$ contained two independent directions, the eighteen original first reads would project to at most two dimensions off their plane, violating the [sixteen-label cap](../rectangles/rectangle-bounds.md). Also $C=\langle z\rangle$ cannot carry a fourth independent row on $I$, by the hyperplane cap on the twenty-two outside second reads.

Finally return to the original forty terms. Test the output modulo $O\otimes H$. The sixteen terms in $I$ vanish. On $K\otimes H$ the outside active second reads have rank $12-3=9$, so the remaining 24 terms can be reduced to fifteen by second-input corrections. But a matrix times a single column costs sixteen, since the first input has sixteen independent entries. This excludes $r=3$.

## 4. Two rows

Let $r=2$, discarding inactive indices as in §3. We have $g\ge3$ by the physical row-plane inequality, $q=6-g$, and $\dim R=4+q$. Again $q\le1$ is impossible, and $g=3$ or $4$.

Write $b$ for the rank of the outside second reads on $z\otimes J$. We have $b\le2$. The kernel of those reads on that block has dimension $4-b$. As before, the two budgets are

$$
m\ge g+4(4-b),\qquad 38-m-b\ge c(R),                    \tag{2}
$$

where $c(R)$ is the cost of multiplication on $R$. We also have

$$
m\ge g+10.                          \tag{3}
$$

Indeed the outputs in $I$ include $O\otimes H$ in their span, where $H=h(X)$. Since $m\ge11$, they project to at least two dimensions off that plane by the [ten-label cap](../rectangles/rectangle-bounds.md). On $L_z$ choose $g$ independent first restrictions, each with nonzero second factor on $z\otimes H$. Their product forms on this restriction are independent. Every output coordinate gives a linear relation between the product forms on the restriction. The output rank of at least ten proves (3).

If $g=4$, §1 puts $R$ in a fixed output plane. It is the full two-by-three space, with cost at least twenty. After the $b$ second-input eliminations in (2), at least twenty original output labels remain. They project off this plane to at least three dimensions by the sixteen-label cap, allowing three further eliminations. Hence $m+b\le15$, inconsistent with (2), (3) for every $b=0,1,2$.

Suppose $g=3$. If the normal to $Rk$ varies, its span has dimension two, since the entire annihilator of $R$ in $O^*\otimes T$ has dimension five. As in §3, $R$ then has full output support and contains $xy$ for a nonzero $x$ at each $y$. Its cost is at least 24, whereas $m+b\ge15$. Thus again all images of $R$ lie in a fixed hyperplane, say $\ker c$ for a nonzero $c\in O^*$.

By the [seven-dimensional bound](../pencil/rows.md), the outside cost is at least 22. After $b$ eliminations, at least one output pivot remains by the hyperplane cap. Thus $m+b\le15$, forcing $m=13,\ b=2$. We show that two output pivots and two second-input pivots can be taken disjointly among the 25 outside labels.

The kernel of $a_I$ on $L$ is $R$ itself. In fact if $a_I(M)=0$ on $L$, multiplication by $z\otimes H$ yields $Mz=0$. Put $L^c=\{M\in L:cM=0\}$. Its dimension is ten since the pencil has no rank-one member. As $R\subset L^c$, the rank of $a_I$ on $L^c$ is three.

Even after deleting any one outside label, the remaining outside outputs project to rank at least two under $W_i\mapsto c W_i$. Otherwise there is a three-dimensional space of tests $c\otimes v$ whose outputs use only $I$ and the deleted label. These compute $(cM)Bv$ for three independent $v$, with $cM$ arbitrary on $L$. One may simultaneously cancel three independent first reads in $I$ by adjusting in $L^c$. This would leave $14-3=11$ terms for twelve independent second coordinates.

Choose two second pivots $i,j$ on $z\otimes J$. If the other projected outputs have rank at least two, we are done. Otherwise they span a line, with both $cW_i$ and $cW_j$ off the line by the preceding paragraph. Choose a third label $s$ with nonzero second read on the block, possible since at least seven outside labels see it by the hyperplane cap. It can replace one of $i,j$, say $j$, in the second pivot pair. Take $j$ as an output pivot and use any nonzero projected output outside the three indices as the second output pivot, again possible by the hyperplane cap. Thus the four disjoint eliminations leave 21 terms for $R$, which is impossible.

Combining §§2–4, **if the physical lift has all its columns on the fixed line $z$, its rank is at most one**. We have not assumed any extension of $u$ along a curve through this plane.

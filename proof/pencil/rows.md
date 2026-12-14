# A physical row inequality at an arbitrary point

Use an eligible pencil spanned by **two original first reads** in a complex forty-term formula. Exactly those two labels are inactive on $L=S^\perp$ by [the active length theorem](forty.md). For any $0\ne z\in K$ and any $p$-space $H\subset R$, $2\le p\le4$, let $G$ be the set of active indices whose second reads do not vanish identically on $z\otimes H$. Then

$$
\operatorname{rank}(a_i|_{L_z}:i\in G)>p,\qquad
                       L_z=\{M\in L:Mz=0\}.                         \tag{1}
$$

The proof uses [the rectangular appendix](../rectangles/rectangle-bounds.md). All four-dimensional spaces are as in [Radial evaluations](radial.md). Unlike several of the earlier results, the treatment of the two omitted labels uses independence of the two original anchors.

## 1. Four additional rectangular estimates

The cost of a space of first matrices is the exact rank with an unrestricted second matrix having four columns. In a four-by-three rectangle the costs on dimensions six through eleven are at least

$$
20,\quad22,\quad24,\quad25,\quad28,\quad29.       \tag{2}
$$

The bound at nine here only uses the one at eight, by imposing one independent first read. We also use cost at least 22 for a six-space in four-by-two with full four-dimensional column support.

Here is a convenient variant of the tangent calculation in §2 of the appendix. Suppose a first space has both supports full in format $a\times b$. Take an irreducible family of first matrices $xy^t$ in the space dominating $[y]$ and a general smooth point in this family. If $j$ of the $n_0$ terms are active there, their second reads are injective because $[y]$ varies densely, and the rank $w$ of their outputs is at least $4a-(n_0-j)$ by full support of all outputs. The inactive reads vanish also on the tangents. The same quotient calculation gives

$$
k=j-w-4(b-1)\le n_0-4(a+b-1),\qquad
    2k\ \ge\ 4\operatorname{rank}(p_s q_t^t-p_t q_s^t),
$$

where $p_s,p_t$ are column derivatives modulo $x$ and $q_s,q_t$ row derivatives modulo $y$. This follows by bounding each of the two pairings on the left of the tangent identity by $k$. In particular at any point where the two projected tangent ranks are both at least two we gain four terms, by taking a pair independent on both sides. When the row tangent rank is at least two and the column projection is nonconstant, we gain at least two. Ranks of the differentials here are generic ranks in characteristic zero.

For dimensions seven and eight use the dimension-preserving reduction in §1 of the appendix. The minimal-format bound already gives 24 for $a+b\ge7$. In two-by-four or four-by-two the full and hyperplane estimates suffice. In three-by-three, at dimension eight a rank-two or higher normal gives the irreducible hypersurface of the tangent calculation, with both projections dominant, so the cost is at least 24. If the normal has rank one, put the missing entry in the last row. Use four output-test pivots in this row and then set the row to zero, leaving the full two-by-three block of cost 20.

In three-by-three at dimension seven let $A_1,A_2$ span the normals. If their combined images fill three dimensions, $A_1 y,A_2 y$ are independent at general $y$ by the pointwise-dependence test in the appendix. Their annihilator gives a nonconstant $[x]$ as $[y]$ varies, and hence at least 22 terms. Transpose if the other support is full. Otherwise put both normals in the lower two-by-two block. The allowed pencil in that block contains a nonzero rank-one member by the determinant. Choose it as the middle diagonal matrix unit. The first space contains

$$
\begin{pmatrix}a&b&c\\ d&e&0\\ f&0&0\end{pmatrix}.
$$

Use the last row of the second matrix to annul four terms and then set $c=0$. These pivots are available by the product at $c=1$ alone. Next use four output-test pivots in the last row by the product at $f=1$ alone, and set $f=0$. The full two-by-two block costs fourteen, giving $8+14=22$.

For dimension ten in four-by-three use the two normals and the family of all solutions $[x]$ over general $[y]$. The fibers are projective spaces of dimension at least one. Both supports of the whole matrix space are full. If the column projection has dimension at least two the tangent estimate gives $24+4$. Otherwise the projective lines in the irreducible one-dimensional image closure all coincide. Thus a full two-by-three block lies in the space. Use eight output-test pivots on the complementary rows and restrict to that block to obtain $8+20$. Dimensions six and eleven in (2) follow from the appendix.

For the six-space in four-by-two with full column support, the two normals cannot have a common image line, as then the six-space would be the entire three-by-two block on a hyperplane. Hence at general $[y]$ the two images are independent, so the solution fiber in $[x]$ is a projective line. A nontrivial tangent along this fiber paired with one moving $[y]$ gives $20+2$.

## 2. The original labels and the two supports

Suppose (1) fails. Put

$$
g=\operatorname{rank}(a_i|_{L_z}:i\in G),\quad k=|G|,\qquad
    b=\operatorname{rank}(V_i|_{z\otimes R}:i\notin G\text{ active}).
$$

Here $V_i$ is the second read, $b\le4-p$, and $g\le p$. The active formula on $L$ gives

$$
g+4(4-b)\le k\le38-b-c_{10-g},                  \tag{3}
$$

where $c_{10-g}$ is from (2). For the first inequality take the common kernel of the outside active second reads on $z\otimes R$. Its rows have dimension $4-b$, and $Mz$ is unrestricted, so all $4(4-b)$ outputs are needed after using $L_z$ to annul $g$ first reads of $G$. For the second inequality restrict to the joint kernel of those first reads on the ten-space $L_z$ and use $z\otimes R$ to annul $b$ outside second reads.

When $b=0$ the outside active second reads lie on a support hyperplane, hence number at most eighteen. They cannot supply the twenty required in (3). For $b=1$ the only possibility from (3) is $p=g=3,\ k=15$. For $b=2$ one has $p=2$ and the possibilities are

$$
(g,k)=(0,8),\quad (1,9\text{ to }11),\quad
                                           (2,10\text{ to }12).
$$

In particular $4-b=p$.

Let $Y_0=\langle W_i:i\in G\rangle\subset O\otimes R$ be the space of output matrices. It contains $O\otimes H$. Write $\dim Y_0=4p+t$. Then

$$
k\ge4p+g+t .                       \tag{4}
$$

In fact the $k$ products of scalar forms on $L\times(z\otimes H)$ contain in their span the $4p$ product coordinates vanishing on $L_z$. Their restrictions there span at least $g$ dimensions, by independent first factors with nonzero second factors. The projection of the outputs modulo $O\otimes H$ gives $t$ independent relations among the products.

The joint kernel of all active second reads outside $G$, on the **entire** second space, equals $z\otimes H$. To check this, let $A=S+\langle a_i:i\in G\rangle$. We have $\dim A\le 2+4+g$, and $A$ contains $O^*\otimes z$. For any second input in that joint kernel, its product is decoded by $G$ on $L$, so $A$ contains $O^*$ times all its column directions. If it contains a second independent column direction then $A$ contains a full eight-space on an inner plane. For $p=2$ this is impossible since $\dim A\le8$ and $S$ contains a matrix of rank at least three. For $p=3$ it gives projected rank at most one away from a support plane for fifteen first coefficients, violating the cap of ten. Thus the only direction is $z$, where the kernel has dimension $4-b=p$ as claimed.

## 3. Restoring the anchors that see the chosen input

Enlarge $G$ to $G_*$ by adjoining whichever of the two original anchors have nonzero second restriction to $z\otimes H$. Their outputs belong to $Y_0$. Indeed, on the full first space and $z\otimes H$, projection of the product modulo $Y_0$ leaves only the anchor terms, and their two original first forms are independent. This proves the assertion separately for each effective anchor.

Write $k_*=|G_*|$. The outside original second reads still have exactly $z\otimes H$ as joint kernel. Therefore

$$
\operatorname{cost}(Y_0^\perp)\le40-k_*-3p.       \tag{5}
$$

In the dual product with a test in $Y_0^\perp$, use $K\otimes H$ to annul $4p-p$ outside second reads. The cost convention is unchanged by cyclicity. We also have

$$
a=\operatorname{rank}(a_i|_{\{Mz=0\}}:i\in G_*)
                     \le k_*-\dim Y_0,                           \tag{6}
$$

where the kernel $Mz=0$ now has dimension twelve in the unrestricted first space. Indeed take a general $h\in H$. All the second factors in $G_*$ are then nonzero on $z\otimes h$, and the product vanishes for $Mz=0$.

For $p=3$, (4) gives $t=0$, so $Y_0^\perp$ is a full four-by-one test block of cost sixteen. Equation (5) forces $k_*=15$. The 25 outside second coefficients thus have projected rank one away from the hyperplane support corresponding to $z^\perp$. Apply (3) of the [rectangular appendix](../rectangles/rectangle-bounds.md) to those 25 labels in a three-plus-one split with $a=1$ there. The other fifteen must cover three free dimensions of cost twelve, so the substitution parameter $b$ there is at most three. The chosen 25 must then supply a nine-space or larger in four-by-three plus one term, requiring at least $25+1$ by (2). This is impossible.

For $p=2$, if $g=0$, then $k=8,\ t=0$. The opposite test is the full four-by-two of cost 26, so (5) gives $k_*=8$ and (6) gives $a=0$. All eight first coefficients would lie on a support line, exceeding the cap of seven. Otherwise $k\ge9$, so the support plane cap forces $t\ge1$. By (4) and the list after (3), $t\le2$.

* For $t=1$, the complementary hyperplane in four-by-two costs 24. Thus (5) gives $k_*\le10$, so $k_*=10$ and $a\le1$.
* For $t=2$ we have $k_*\ge11$. If $k_*\le12$, then $a\le k_*-10$.

These cases are impossible. Restrict the twelve-space $Mz=0$ by $G_*$, leaving at least $12-a$ dimensions, and use $z\otimes R$ to annul two outside second reads. For $k_*=10$ or 11 at least eleven dimensions survive, of cost 29, but only $40-k_*-2\le28$ terms remain. For $k_*=12$ the ten retained dimensions cost 28 and only 26 terms remain.

## 4. The six-dimensional complementary rectangle

We have $t=2,\ k_*\ge13$, so (5) gives cost at most 21 on $Y_0^\perp$, a six-space in four-by-two. By §1 this space has column support of dimension three, so it is exactly $c^\perp\otimes H^\perp$ for some nonzero $c\in O$. Hence

$$
Y_0=O\otimes H+c\otimes R.
$$

Let $Z$ collect all original terms with outputs in $Y_0$. The projected rank away from the support plane $H$ is at most two, giving $|Z|\le16$ by the rectangular appendix.

In the dual calculation of (5), omit all of $Z$ and take a basis of the remaining second reads restricted to $K\otimes H$ as pivots. The number surviving still does not exceed 21, since each extra omitted term decreases the available rank by at most one. The six-space is a full three-by-two block of cost at least twenty. The scalar bilinear products of the surviving terms therefore span at least twenty dimensions, since dependent products can be removed by recombining the output coefficients. Here the output coefficients are the original first reads. All true outputs of the dual product annihilate $c\otimes K^*$, so the restrictions of the surviving first reads to this four-space have rank at most one. Choose $X\subset K^*$ of dimension three with every such read vanishing on $c\otimes X$.

This also holds for all the pivots. Use the original formula at $M=cx^t,\ x\in X,\ B\in K\otimes H$ and test against any $C\in Y_0^\perp$. The true value is zero, the outputs of $Z$ are killed by $C$, and all surviving first reads vanish. The pivot second restrictions are independent, so each pivot must have $a_i(cx^t)\langle W_i,C\rangle=0$ for all such $C,x$. Since it is outside $Z$, some $C$ detects it.

Thus the labels of $Z$ alone supply the product of $cx^t,\ x\in X$, with arbitrary $B$. Their tensors $(x\mapsto a_i(cx^t))\otimes W_i$ span a space containing $X^*\otimes(c\otimes R)$, of dimension twelve. If $q$ of the first factors are nonzero, projection modulo $c\otimes R$ in the output factor has dimension at most $q-12$. Evaluating at a general $x\in X$ shows that the corresponding $q$ projected outputs span at most this many dimensions. But all of $Z$ span $Y_0$, whose projection has dimension six. Consequently $6\le(q-12)+(|Z|-q)$, forcing $|Z|\ge18$. This contradiction proves (1).

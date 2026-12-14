# A two-dimensional family on every plane in a fixed hyperplane

This note rules out $\dim R\ge2$ in [the one-jump calculation](../extensions/horizontal.md). The statement is independent of the interpolation by the eight points. We use only a forty-term original table with eligible original anchors and the stated families of physical lifts over $\mathbb C$.

Let $D_1=\ker\kappa\subset K$ have dimension three. Let $I$ be a set of active indices, and put

$$
R=\{M\in L:a_i(M)=0\ (i\in I)\}\ \subset\ O\otimes\kappa,\qquad
 t=\dim R .
$$

Assume that for general two-planes $D\subset D_1$ there is a linear space of words $U(D)\subset\mathbb C^I$ of dimension at least two, of joint support $I$, satisfying

$$
D_M u=V(H_u(M)),\qquad H_u(M)\in D\otimes J
                  \quad(M\in X_D=\{M\in L:MD=0\}).
$$

The columns of $H_u(X_D)$ are assumed to span $D$ for **every** nonzero $u\in U(D)$. In the one-jump calculation one takes all the words from the contraction kernel on $\mathcal T_h$. At general $D$ their joint support equals $I$ because the interpolated tensor along a general pencil has this support at its general point. The two anchors are independent on the unrestricted space killing a general such $D$, since only finitely many planes support a rank-two anchor combination. Thus $\dim X_D=6$.

We claim $t\le1$.

## 1. An extra physical direction

For any subset $I'$ of active labels, the column span of physical inputs with active support in $I'$ is fixed. If this space contains general $D\subset D_1$, it contains $D_1$. More precisely, when choosing $D$, avoid the finitely many proper closed conditions of containment in any of these spaces not containing $D_1$. Apply this to the support of every $u\in U(D)\setminus0$. If $H_u(M)=0$, then $a_i(M)=0$ on that support. Multiplication gives $M D_1=0$. In particular

$$
\ker H_u\subset L_{D_1}=\{M\in L:MD_1=0\}.
$$

For general $u$, the kernel is exactly $R$, by its full support on $I$ and $R\subset X_D$.

Let $S$ be the exact support of $R$ in the original table, of size $n$. It is disjoint from $I$ and from the anchors. Write

$$
\mathcal H=\{B:V_i(B)=0\ (i\in S)\},\qquad d=\dim\mathcal H.
$$

Assume $t\ge2$. Then $\mathcal H\subset D_1\otimes J$ by multiplying on $R$, and every $H_u(X_D)$ lies in $\mathcal H\cap(D\otimes J)$. The latter space has dimension at least $7-t$. Indeed if it only has dimension $6-t$, choose two independent words $u,v$ of full support in $I$. Both $H_u,H_v$ induce isomorphisms on $X_D/R$ onto that space. Via the injection $V H_u$, the endomorphism $H_u^{-1}H_v$ becomes the restriction of the diagonal with entries $v_i/u_i$ on $I$. Thus it is diagonalizable. Every eigenvector belongs to $L_{D_1}/R$ by using the nonzero word $v-\lambda u$ for its eigenvalue $\lambda$. This is impossible since $\dim L_{D_1}\le4<6$.

Choose three coordinate planes in $D_1$ in a general basis. The sum of the three dimensions of the intersections just bounded is at most $2d$. Indeed the three projections to the omitted coordinates together separate $\mathcal H$, so the sum of their ranks is at least $d$. This gives

$$
\begin{array}{c|ccc}
            t&2&3&4\\ \hline
            d\ \text{at least}&8&6&5 .
 \end{array}                                                       \tag{1}
$$


## 2. Three bounds on the exact support

Write $R=X\otimes\kappa$, $\dim X=t$. The span $\mathcal W=\langle W_i:i\in S\rangle$ contains $X\otimes J$ by the product, so $w=\dim\mathcal W\ge4t$. The space of **unrestricted** first matrices with first support contained in $S$ is exactly $R$. Such matrices kill the two anchors and the labels of $I$, and the reverse inclusion is the definition of $S$.

Use $c(B)$ for the multiplication cost of a subspace in one slot, with both other slots unrestricted. For $\mathcal H$ in the three-by-four rectangle we have the bounds

$$
\begin{array}{c|rrrrrrrr}
 d&5&6&7&8&9&10&11&12\\ \hline
 c(\mathcal H)\ge&18&20&22&24&25&28&29&31 .
\end{array}
$$

See [the rectangular appendix](../rectangles/rectangle-bounds.md) and [the additional bounds](../pencil/rows.md).

We have

$$
\begin{split}
          n&\ge w+12-d,\\
       40-n&\ge c(\mathcal H)+4-t,\\
       40-n&\ge c(\mathcal W^\perp)+3t .                          \tag{2}
 \end{split}
$$


The first bound is the matrix rank inequality for multiplication at a general member of $R$, of rank four as a map of the physical input. Its exact support is $S$, on which the second reads have rank $16-d$. For the second bound, on $\mathcal H$ only labels in $S^c$ contribute and the space $O\otimes\kappa$ gives free first corrections of rank $4-t$ there. For the third bound, on tests in $\mathcal W^\perp$ only $S^c$ contributes. The first corrections with image in $X$ have dimension $4t$ and kernel $R$ on $S^c$.

Here is a refinement. Suppose $\mathcal W$ contains $O\otimes j$ for a nonzero row $j$. Let

$$
S^+=\{i:W_i\in\mathcal W\},\quad n^+=|S^+|,\qquad
 b=\operatorname{rank} V_{(S^+)^c}|_{K\otimes j},
$$

using original second reads on these labels. Then

$$
40-n\ \ge\ c(\mathcal W^\perp)+3t+b.              \tag{3}
$$

Indeed on $(S^+)^c$ we lose at most $n^+-n$ first correction ranks. The second corrections on $K\otimes j$ have rank $b$, and the two correction spaces in label coordinates are orthogonal under the invertible diagonal of a general test in $\mathcal W^\perp$. Thus they admit disjoint pivot sets: a vector of the second space supported entirely on a pivot set of the first must be zero. Both eliminations can be performed simultaneously.

If $b<4$, the physical inputs $k\otimes j$ seen only in $S^+$ form a $(4-b)$-space. Their general exact support $G\subset S^+$ has first-read rank at least $4(4-b)$, since multiplication on them recovers the action of the entire first matrix on $4-b$ independent columns. Also $\operatorname{rank}W_G\ge w-n^++|G|$. At one general such nonzero input the product has rank four, so

$$
n^+\ge w+12-4b .                         \tag{4}
$$


## 3. The short count

Use the original-label caps in [the rectangular appendix](../rectangles/rectangle-bounds.md) §5. In particular, if $w=4t+j'$, then all $n^+$ labels project to at most $j'$ dimensions off $X\otimes J$. For a hyperplane $X$ and $j'=1$, the cap is 23: if 24 such labels were selected, (3) of that appendix for $s=3$ would leave at most four outside second directions on the three-column block, forcing the 24 to compute at least an eight-space with one first pivot if the projection is nonzero. If zero, the hyperplane cap is 18.

For $t=4$ we have $w=16,\ d\ge5$. The first two inequalities of (2) demand $c(\mathcal H)-d\le12$, contrary to the table.

For $t=3$, $d\ge6,\ w\ge12$. The first two inequalities of (2) give $w\le27+d-c(\mathcal H)$, forcing $d=6$ or $7$, with $w\le13$ or $12$, respectively. If $w=12$, its complementary test space is a full one-by-four block and costs 16. Thus $n\le15$ by the last inequality, whereas $n\ge24-d$. The remaining case $w=13,\ d=6$ has $n=19$ and a complementary one-by-three block of cost 12. The space $\mathcal W$ contains a full $O\otimes j$. As $n^+\le23$, (4) forces $b\ge1$, contradicting (3).

For $t=2$, $d\ge8,\ w\ge8$, and $w\le26+d-c(\mathcal H)$. At $w=8$, the plane cap $n\le8$ and $n\ge20-d$ require $d=12$, which violates the last bound on $w$. At $w=9$, the cap $n\le10$ requires $d\ge11$, again impossible. Thus only $w=10,\ d=8$ or $9$ remains, and $n=14$ or $13$, respectively. Now $\mathcal W^\perp$ is a six-space in a two-by-four rectangle. If it has full four-dimensional support on the long side, its [cost is at least 22](../pencil/rows.md), contradicting (2). Otherwise it is a complete two-by-three block, of cost at least 20. Thus $\mathcal W$ contains $O\otimes j$ for a nonzero row $j$. Since $n^+\le16$ by projection off the plane, (4) gives $b\ge2$. Again (3) is impossible.

This proves that all the cases $t\ge2$ are excluded.

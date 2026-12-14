# Each radial input in a disjoint pair needs twelve output directions

This is a length-40 lemma. It uses neither the simultaneous coefficient classification nor injectivity at special points of the Schubert line. Work with 38 active terms on the annihilator $L$ of two eligible first anchors in the original length-40 table. Keep the notation $W D_M V(B)=MB$ on $L$, with $M:K\to O$ and $B\in K\otimes J$.

Let $K_0\subset K$ have dimension two and $y$ range generally in its annihilator. Suppose a family of radial inputs $M_y=x(y)y\in L$ has fixed active support $S$, and the active second reads of a collection of physical inputs

$$
t\otimes u(t),\qquad 0\ne u(t)\in J,\quad
                           [t]\text{ general in }\mathbb P K_0
$$

are all supported in $S$. There is no requirement that these physical inputs have zero reads on the two anchors. Then

$$
\boxed{w=\operatorname{rank}W_S\ge12,
                              \qquad |S|\ge18.}                       \tag{1}
$$

This applies to each radial factor of a rank-two deficient square in [the square-divisor setting](square-divisor.md). There one takes the support of the radial factor on **all** 38 active positions, including any positions outside the support of the intrinsic word. One may fix the finite support on a dominating component of the incidence. For $y$ and a corresponding $k$ fixed generally, the radial factor can be kept fixed as $t$ varies, as in §3 of that note.

We use the [corner-support bounds](../planes/corner-support.md). A four-space in two by four that is not a full two-by-two corner costs at least sixteen. A full two-by-two corner needs at least 24 supporting labels of the original table, and a full three-by-two or two-by-three corner needs at least 25. Inside a three-by-three rectangle the costs at dimensions five and six are at least eighteen and twenty by the dimension-preserving argument and the two-by-three bounds in the [rectangular appendix](../rectangles/rectangle-bounds.md), §§1–3. At dimensions seven through nine use the [bounds 22, 24, 25](../pencil/rows.md), §1. We use the original-label caps in §5 of the rectangular appendix. In particular, projected rank at most one off a support hyperplane permits at most twenty-three labels. Indeed select 24 labels with $s=3,\ a=1$ there. The complementary three-dimensional outer product needs twelve terms, so $b\le4$, and the selected labels need at least $24+1$ terms by the eight-dimensional bound. At $a=0$ the support hyperplane cap already gives eighteen.

## 1. Two complementary calculations

Write $n=|S|$. Let $\mathcal W$ be the span of the outputs on $S$, and take maximal subspaces $O_0\subset O,\ J_0\subset J$ such that

$$
O_0\otimes J+O\otimes J_0\subset\mathcal W .
$$

Their dimensions $o,h$ are both positive. Indeed multiplication at $M_y$ yields the whole $x(y)\otimes J$. The supported physical inputs give all of $O\otimes u(t)$ by surjectivity of evaluation at $t$ on $L$, since there is no rank-one anchor combination.

Put $E=\ker V_S$ as a subspace of physical inputs and $d=\dim E$. This kernel is contained in $K_0\otimes J$, since all $M_y B$ vanish on it. The restrictions of $V_S$ to $K_0\otimes J$ separate the span of the indicated $t\otimes u(t)$, of dimension at least two by their first factors. In particular $d\le6$. The product at one general $M_y$ has rank four, so the rank inequality applied on its exact support gives

$$
n\ge w+12-d\ge w+6.                      \tag{2}
$$


For the first complementary calculation take

$$
Z=\mathcal W^\perp\subset O_0^\perp\otimes J_0^\perp,
         \qquad S^+=\{i:W_i\in\mathcal W\},\quad n^+=|S^+|.
$$

Here all original labels are considered, including both anchors. For any space of inputs or tests $D$, denote its multiplication cost by $r(D)$. On the $40-n^+$ remaining labels, let $p,q$ be the ranks of the first and second reads on $O_0\otimes K^*$ and $K\otimes J_0$ respectively. These corrections are invisible to all tests in $Z$. A general test is nonzero on each remaining label, so the two correction images are orthogonal under an invertible diagonal pairing. They have disjoint pivot sets. After choosing pivots on one side, the remaining restriction on the other side has full rank, since a vector supported on the first pivots and orthogonal to the first side must vanish. Eliminating both sets gives

$$
40-n^+\ge r(Z)+p+q.                    \tag{3}
$$


If $n^+<w+12$, both $p,q$ are at least one. For example $p=0$ puts all reads of $x\otimes K^*$, for any nonzero $x\in O_0$, on $S^+$. The exact support $G$ of a general member of that four-space then separates all sixteen second inputs since all $yB$ are recovered. Also $\operatorname{rank}W_G\ge w-n^++|G|$. The rank inequality on its product of rank four gives $|G|\ge16+w-n^++|G|-4$, a contradiction. The same argument by symmetry gives the claim for $q$.

For the second complementary calculation put $X'=\ker a_{S^c}$ on the unrestricted first slot, using all original labels, and let $K_E$ be the sum of the column spaces of the elements of $E$, of dimension $k_E$. Every $M\in X'$ kills $K_E$, since its first support is disjoint from the second support of $E$. Also $\operatorname{im}M\subset O_0$ by testing it against all second inputs. Thus $\dim X'\le o(4-k_E)$. Only $S^c$ is used for multiplication on $E$. First inputs killing $K_E$ give free corrections there, so

$$
40-n\ge r(E)+4(4-k_E)-\dim X'
                       \ge r(E)+(4-o)(4-k_E).                   \tag{4}
$$

In particular if $k_E=2$ there are at least $8-2o$ such corrections. If $k_E=1$, multiplication costs $4d$ since the outputs span that many dimensions.


## 2. Excluding output rank at most ten

Since $w\ge4o+4h-oh\ge7$, assume first $7\le w\le9$. The respective costs of $Z$ of dimension $16-w$ are at least 25, 24, 22. Thus $n^+<w+12$ and $p,q\ge1$ in (3). This gives $n^+\le13,14,16$, respectively. There are at least 24 outside labels, so both $p,q\ge2$ by the hyperplane projection cap. This gives $n^+\le11,12,14$, respectively, impossible by (2).

At $w=10$, (2) gives $n\ge16$, while the cost of $Z$ is at least 20. Then $p,q\ge1$ as above and $n^+\le18$. Both $o,h$ must equal one. Indeed if either reached two, $Z$ of dimension six would be a complete two-by-three or three-by-two rectangle supported on at most $40-n^+\le24$ labels. The [second corner-support bound](../planes/corner-support.md) requires at least 25 labels for that rectangle.

If $n=16,17$, respectively, (2) gives $d\ge6,5$, hence $k_E=2$. Inequality (4) requires $40-n\ge20+6,18+6$, respectively, impossible. If $n=18$ then $n=n^+$, and $d\ge4$. At $k_E=1$, (4) would require $40-n\ge16+9$. At $k_E=2$ we have $\dim X'\le2$, so $p\ge4-2=2$ on the complement of $S=S^+$, since $X'\subset O_0\otimes K^*$. In (3) this gives $40-18\ge20+2+1$, a contradiction.

## 3. Excluding output rank eleven

Here $n\ge17$, while $Z$ of dimension five costs at least eighteen. Thus $n^+\le22<w+12$, giving $p,q\ge1$ and $n^+\le20$. We have $o\le2$ by $\dim Z\le(4-o)(4-h)$.

Suppose $o=2$. Since there are at least twenty labels outside $S^+$, we have $p\ge3$ by the rank-two projection cap for a support plane, and $n^+\le18$ by (3). For $n=17$, $d\ge6$ and (4) gives $40-n\ge20+4$, impossible. For $n=18$, $d\ge5$ and $k_E=2$. Then $n=n^+$, and $p\ge8-\dim X'\ge4$. Equation (3) gives $40-18\ge18+4+1$, impossible.

Finally let $o=1$. For $n=17,18,19$ we have $d\ge6,5,4$, respectively. If $k_E=1$, (4) gives $40-n\ge16+9$, impossible. Otherwise the costs of $E$ are at least 20, 18, 16, respectively. In the last case a complete corner is excluded by its original support size at most 21. Adding six corrections in (4) yields a contradiction in all three cases. For $n=20$, $d\ge3$, and $k_E=1$ gives $40-n\ge12+9$. With $k_E=2$ we have $n=n^+$ and $p\ge2$ as before. In (3) this gives $40-20\ge18+2+1$, again impossible. This proves (1).

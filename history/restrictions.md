# Additional restrictions on the form of a formula

These observations concern measurements at length 47, specified restrictions, symmetries, or prescribed zero positions. They do not enter the proof of the lower bound 41. Throughout, $M$ denotes the space of four-by-four matrices over the indicated field.

## 1. A rank loss at 47 and a real flag

Two small necessary conditions illustrate how the length enters. For a proposed formula $XY=\sum_{i=1}^r a_i(X)b_i(Y)C_i$, take a $q\times q$ block matrix $X=(X_{uv})$ with blocks in $M$, and put $D_i=(a_i(X_{uv}))$, $\Delta=\bigoplus_i D_i$. Let $V$ collect the $b_i$ and let $U$ have columns $C_i$, both extended to $q$ copies with coordinates ordered by label. Define $d_b,d_c$ as the deficiencies from $16q$ of the ranks of $\Delta V,U\Delta$.

If all $D_i^2=0$, then

$$
2(d_b+d_c)+4\operatorname{rank}(X^2)\ \ge\ (48-r)q.
$$

Indeed $U\Delta V$ acts as $X$ on each of four columns. Sylvester's rank inequality inside the image of $\Delta$ gives $32q-d_b-d_c\le\operatorname{rank}\Delta+4\operatorname{rank}X$. Use $\operatorname{rank}\Delta\le rq/2$ and $2\operatorname{rank}X\le4q+\operatorname{rank}(X^2)$. When $X^2=0$ as well, 47 terms force a total deficiency of at least $\lceil q/2\rceil$. The bound at 48 is zero.

For a second test, let $D$ be any real measurement map with at most 47 coordinates. Fix $F_0\subset F$ in the first input, of dimensions six and nine, and a six-space $V$ in the second. Some eight-space $F_0\subset P\subset F$ satisfies

$$
\operatorname{rank}D|_{P\otimes V}\le46.
$$

Take seven independent tensors in the kernel on $F\otimes V$, possible since $54-47=7$. Seek $[\alpha]\in\mathbb P((F/F_0)^*)$, $[z]\in\mathbb P(V^*)$ such that $\alpha\otimes z$ kills them all. The Segre variety $\mathbb P^2\times\mathbb P^5$ has degree $\binom72=21$. For seven general real hyperplanes its transverse intersection contains a real point by conjugation. Approximation and compactness give a real point for the given equations. Contraction by $\alpha$ sends the seven tensors into $\ker z$ of dimension five, leaving two independent relations on $P=\ker\alpha$ tensored with $V$. This argument gives a real flag even for rational data. It does not guarantee a rational one.

## 2. A cross of seven entries costs exactly 28

Restrict the third matrix in $\operatorname{tr}(ABC)$ to the last row and column. With $x_j^t,y^t$ the first three rows and last row of $A$, and $z_j,w$ the first three columns and last column of $B$, this gives

$$
\sum_{j=1}^3 v_j x_j^t w+\sum_{j=1}^3 u_j y^t z_j+t y^t w .
$$

Expansion costs 28 products over any field. For the lower bound, the first forms restricted to $x$ span twelve dimensions by nondegeneracy. Set twelve independent ones to zero, solving for $x$ in terms of $y$, and then put $v=0$. The flattening in $z,w$ has rank sixteen since the sixteen products of the coordinates of $y$ with $u_1,u_2,u_3,t$ are independent. This proves equality.

It follows immediately that a list of 47 can have at most nineteen reads supported on one prescribed three-by-three block in a single slot. A separate equality analysis, not reproduced here, reports an upper bound of eighteen for rational formulas by comparing the remaining three-by-three product with the terms attaining 28 on the cross.

## 3. Two rational symmetry obstructions

Write the trace tensor in the three factors $U\otimes V^*,V\otimes W^*,W\otimes U^*$ with all vertex spaces four-dimensional. Let a cyclic group of order five act rationally at the vertices. Suppose the projective set of nonzero simple terms is stable, with arbitrary weights. If exactly one vertex moves, the length is at least **80**. If exactly two move, it is at least **50**.

A moving vertex carries the irreducible rational cyclotomic representation. A factor joining a moving to a fixed vertex has no rational invariant line. Thus each projective orbit has size five. Merge coincident directions and average over the group, writing the sum as $m$ orbit sums with $5m\le r$. In $\mathbb Q(\zeta_5)$ choose eigenbases indexed by $1,2,3,4$, related by $\sigma_i(\zeta_5)=\zeta_5^i$.

If only $U$ moves, fix its first eigenindex in both adjacent factors. Flatten against the full middle factor. The target has rank sixteen, and the opposite characters cancel so each orbit gives at most one rank. Hence $m\ge16$. Equality is attained by writing the identity on the sum-zero hyperplane in $\mathbb Q^5$ as the sum of the five projected coordinate vectors times the restricted coordinate forms, and using ordinary bases at the other vertices.

If $U,W$ move, keep the coordinates $(1,a),(b,1),(i,i)$. Each orbit contributes five identical values. For an orbit seed $A_s\otimes B_s\otimes C_s$, put $P_{as}=(A_s)_{1a}$, $Q_{bs}=(B_s)_{b1}$, $d_s=5(C_s)_{11}$. The target equations are

$$
P D_i Q^t=\delta_{i1} I_4,\qquad D_i=\operatorname{diag}(\sigma_i(d_s)).
$$

Discard coordinates with $d_s=0$ and write $m'\le m$ for the number left. Choose a basis $w_1,\ldots,w_4$ of $\operatorname{im}Q^t$ with identity pivot coordinates. The four $D_iw_1$ are independent. Otherwise cancel $w_1$ on its support in a relation, apply the inverse of an automorphism with nonzero coefficient, and multiply back by $w_1$. Applying $P$ contradicts injectivity of $PD_1$ on $\operatorname{im}Q^t$. Thus $\ker P$ contains three independent $D_iw_1$ for $i\ne1$, and three more independent vectors $D_2w_j$, $2\le j\le4$, by the pivot coordinates. Hence $m'-4\ge6$. The case of three moving vertices lies outside this argument.

## 4. Preserving the zero positions of an approximate formula

In [Smirnov's 46-term approximation](https://arxiv.org/pdf/1412.1687), pages 2–7, take the product of the three coordinate supports of each term as a box. Place at most one arbitrary simple tensor in each box and call the sum $H$. If $T$ is exact multiplication, the first flattening of $T-H$ has rank at least eight. In particular an exact 47-term list can match at most 39 terms injectively to the old boxes. This test allows all coefficients within a support to change and keeps the coordinate system fixed.

The following certificate uses zero-based row-major coordinates, with the output in direct order. A flattening column is a pair of right-input and output coordinates. The box number is one-based in the order of terms in the source.

| Left rows | First column | Second column | Box |
|---|---|---|---|
| 4, 6 | (3,7) | (11,7) | 15 |
| 10, 15 | (9,9) | (15,15) | 12 |
| 5, 13 | (5,5) | (4,12) | 22 |
| 2, 14 | (9,1) | (9,13) | 28 |
| 0, 3 | (0,0) | (12,0) | 26 |
| 12, 1 | (0,12) | (4,0) | 13 |
| 8, 9 | (2,10) | (6,10) | 19 |
| 11, 7 | (14,10) | (14,6) | 42 |

The target has ones precisely at $(4i+j,4j+k,4i+k)$. In this order each diagonal two-by-two block is the identity. In every such block the two diagonal entries and the upper-right entry belong only to the indicated box. All 112 entries strictly above the block diagonal vanish in the target and belong to no box. The support check used all 2,208 printed coefficients at the parameter value 0.1, in output, left, right order. A second extraction from the source PDF agreed entry by entry. The rank conclusion uses just the indicated incidences. A simple tensor matching both diagonal entries must be nonzero at the upper-right entry. Thus every block has a discrepancy. Selecting one discrepancy per block gives a triangular minor of order eight with nonzero diagonal, as required.

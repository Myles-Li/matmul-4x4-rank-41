# Large row graphs in a table with 38 active labels

Adopt the [radial notation](radial.md) for an eligible pencil spanned by two independent original reads in a complex forty-term formula. There are [exactly 38 active labels](forty.md). Write $u=n-6=\dim G^+$, $c=f-2$, and $\delta=e-r$. In this note a group consists of the active labels of a single diagonal value of $T$. A supported test for the group is a matrix $C$ whose word $w(C)$ vanishes outside it. The groups, hence their supported test spaces, are fixed over a general open set. We work in either orientation. A full orientation means that the combined column space of the two pencil generators is four-dimensional.

We prove the following exclusions.

* If $r=e=3,\ f\ge7$, then $u<11$.
* If $r=e=4$ and either the orientation is full or $f\ge7$, then $u<10$.
* In a full orientation $r=4,\ e=5$ gives $u<8$.
* If $r>\delta>0,\ u=4(4-\delta)-(r-\delta),\ g=2(4-\delta)$, the orientation is deficient and $f\le3\delta$.

## 1. Tests on a common row

We will need two situations in which a group cannot support $D\otimes v$ with $D$ a two-plane and $v\ne0$ one fixed row. The first is a full orientation. In that case this was shown in [the five-row argument §§5–5.1](../rectangles/profile.md), which here uses just the fixed group, the radial relation $p^t C=x^t C_p$, full support, and the original anchor and support bounds. Recall also that a group's total supported columns then span at most two dimensions. At column dimension two it supports at most two independent tests, irrespective of the rows.

The second situation, valid without full support, is when the group's second reads on $Bv=0$ span at most two dimensions. To prove this, restore the original two inactive labels and keep only positions contributing to $D\otimes v$. The second reads on $Bv=0$ still span at most two dimensions. Indeed the formula at $Bv=0$ is zero on all these tests. Quotient its second factor by the group's restrictions. The two remaining first factors are independent on the unrestricted first matrix space, so each participating anchor restriction is zero in this quotient.

Let $b\le2$ be the resulting restriction rank and $k$ the number of kept labels. They compute $a^t M Bv$ on unrestricted matrices for all $a\in D$, requiring at least eight independent first forms. The first rank is at most $k-b$, by taking a general $a$ detecting every kept label and applying the zero identity at $Bv=0$. If $b=0$ the original line cap already contradicts $k\ge8$. If $b=1,2$, then $k\le8+b$. Indeed $9+b$ such labels would annihilate a $(12-b)$-space on $Bv=0$, of cost at least $30-b$ by [the rectangular bounds](rows.md). On this space the outside output tests may be modified by arbitrary $a\otimes v$, so at most $40-(9+b)-(30-b)=1$ outside output reads are independent on that four-space. At least three independent directions of $a$ use only the chosen $9+b\le11$ terms on unrestricted matrices, requiring at least twelve first forms. This proves the cap. We now have $k=8+b$ and first rank exactly eight. All kept first coefficients must lie in the required first space $D\otimes K$, violating the eight-label plane cap of [Selection §1](selection.md).

In the second situation the restriction bound often follows from the row graph itself. If $e=r$, write $L_1:H\to R$ for the input row lift, so $B_p$ results from applying $L_1$ to each row. Suppose for a group of value $\mu$ that

$$
(L_1-\mu\operatorname{incl})H=v^\perp,\qquad f\ge7 ,
$$

where $v$ is fixed up to scaling. The rowwise image of $F$ under this difference has dimension $f$ by eigenword avoidance. It lies in $Y\otimes v^\perp$, and every second read of the group vanishes there on the image. Their restrictions to $Y\otimes v^\perp$ thus have rank at most $9-f\le2$. On $K\otimes v^\perp$ they still have rank at most two. Three fixed independent reads on that space would stay independent on restriction to general $Y$. Indeed dependence would give a nonzero linear combination supported on the column line of $y$, while the rank-one elements of a fixed projective two-plane have column lines in a locus of dimension at most two.

## 2. Three rows

Suppose $r=e=3,\ f\ge7,\ u\ge11$. In [Four simultaneous slices](four-slices.md) the thirteen-dimensional radial space has at most two finite chains, and its retained dimension is at most nine. Thus the discarded chains have total length at least four. Both chains must be discarded, of lengths at most three each, leaving at least seven dimensions of supported tests.

In the basis $h_0,h_1,h_2,h_3$ of that argument the row $v$ annihilating $(L_1-\mu\operatorname{incl})H$ has values proportional to

$$
(1,\mu,\mu^2,\mu^3).
$$

By radial exchange every supported test at the node $\mu$ has all rows on this line. Thus $v$ is fixed projectively for every group supporting a nonzero test. Section 1 bounds each of their test dimensions by one. We can select six such groups with distinct nodes $\mu_i$ and six fixed row representatives $v_i$, $1\le i\le6$.

Here is an elementary normalization of all six nodes. Form the matrix of these six fixed vectors as columns, and choose any basis of its two-dimensional kernel. The six pairs of entries of this basis give six points of a projective line, up to a common projectivity. They are precisely the six $\mu_i$ up to projectivity. In fact in the indicated coordinates the $i$-th column is $\lambda_i(1,\mu_i,\mu_i^2,\mu_i^3)^t$, and kernel vectors have entries

$$
d_i/\lambda_i,\quad \mu_i d_i/\lambda_i,\qquad
                       d_i=\prod_{j\ne i}(\mu_i-\mu_j)^{-1}.
$$

This follows by interpolation of each monomial of degree at most four at the six points and comparison in degree five.

We may therefore choose the radial basis $x,p$ so that these six node values are constant. A basis change acts by a common fractional linear transformation on all nodes and on the two members of every physical pair by the corresponding linear change. Choose the target values from one ordinary flag, ensuring that all diagonal denominators stay nonzero on a dense open set. This choice is rational, as three ordered nodes determine the projectivity. The transformed input row lift still has a chain basis of the indicated kind. Indeed every nonzero linear combination of the inclusion and $L_1$ is injective, so the transformed pencil has the same property and the input dimension remains $f$.

In this normalization $H,L_1$ are fixed. To see this, the isomorphism $v\mapsto(v(h_0),\ldots,v(h_3))$ is determined up to overall scale by the prescribed images of the first five projective rows. Every four of the five are independent by the Vandermonde determinant. In the first four coordinates the fifth therefore has no zero component, determining all relative scales.

For every active label $i$ the equation on $K\otimes H$

$$
V_i\big((1\otimes (L_1-\mu_i\operatorname{incl}))B\big)=0
$$

is now given by a fixed pencil of forms, with only $\mu_i$ varying. The joint kernel is exactly $F$, by the definition of the input lift and its row graph. The span of these forms thus has dimension $12-f\le5$ and contains $y\otimes H^*$, since $F\subset Y\otimes H$. Over all ordinary flags the span is already generated by the forms at two general flags. For each of the finitely many nonconstant node functions these can be chosen with different values. The resulting span has dimension at most ten, yet must contain $y\otimes H^*$ for general $y$, which requires twelve. This proves the first exclusion.

## 3. Four rows with four paired rows

Take $r=e=4,\ u\ge10$. On tests the lift is given by a row endomorphism $K_1=L_1^*$, by (1) of [Radial evaluations](radial.md). The ambient radial equation $p^t C=K_1(x^t C)$ defines a twelve-space $\mathcal H$, with $G^+$ of codimension at most two. There cannot be a Jordan chain of length two for $K_1$. Indeed the radial spaces on its first and first two rows have dimensions three and six. If $D_1,D_2$ are their intersections with $G^+$, the spaces $D_1,(K_1-\mu)D_2$ lie in the radial three-space and their dimensions sum to $\dim D_2\ge4$. Their intersection would yield a nonzero word in both image and kernel of $T-\mu$, impossible.

An eigenspace of dimension $a$ supplies at least $3a-2$ independent supported tests in its group. Conversely all supported tests for that eigenvalue have their rows in the eigenspace. If the orientation is full, column dimension at most one allows at most $a$ such tests, and column dimension two allows at most two by §1. Thus $a=1$. In a deficient orientation assume $f\ge7$. For $a\ge2$, in the twelve-space $Y\otimes R$ the input eigenspace block of dimension $3a$ meets $F$ nontrivially, contradicting eigenword avoidance. Thus again $a=1$.

Consequently there are four distinct values $\mu_j$ with fixed eigenrow lines $v_j$, determined by their supported tests. Each group has exactly one independent supported test $a_j\otimes v_j$ by §1, using $\operatorname{im}(L_1-\mu_j)=v_j^\perp$ in the deficient orientation. For each $j$ the image of $K_1-\mu_j$ on $G^+$ has dimension at least nine. It therefore fills the direct sum of the other three radial spaces

$$
(p-\mu_k x)^\perp\otimes v_k,\quad k\ne j .
$$

The output coefficients $W_i$ at positions of group $j$ annihilate this sum by the diagonal lift equation. In particular $W_i v_k\in\langle p-\mu_k x\rangle$ for $k\ne j$. A fixed nonzero vector on that line for general flags must annihilate the total pencil column space. Thus at most one of the four lines can be fixed, and for varying lines these vectors vanish.

Choose two groups $j,k$ including the exceptional one, if any, as $k$. Their outputs all have rows in the plane of $h_j,h_k$, where the $h$'s are dual to the $v$'s. Hence together they have at most eight labels. For either $s=j,k$, the scalar test $a_s^t M Bv_s$ on $L$ needs four labels because $M^t a_s$ varies freely. Thus each has exactly four, its second reads form a basis of the functionals on $Bv_s$, and its first reads vanish on $L$ whenever $a_s^tM=0$, by comparison in this basis.

In the original unrestricted formula impose $C h_j=C h_k=0$, removing these eight terms. Adding to $B$ an arbitrary element of $U=K\otimes\langle h_j,h_k\rangle$ does not affect $BC^t$, so the outside second reads on $U$ have rank at most $40-8-26=6$ by the full inner-two bound. Take a nonzero $B=b_j\otimes h_j+b_k\otimes h_k$ there killed by all outside second reads. Return to $L$, and evaluate on $v_j$. Every output of group $k$ kills $v_j$, so $M b_j=0$ for all $M\in L$ with $a_j^tM=0$. If $b_j\ne0$ the latter evaluation has rank three before imposing the two pencil equations, a contradiction. Now $b_j=0$ removes all group $j$ terms. The same calculation for $k$ gives $b_k=0$, impossible.

## 4. Four rows with five paired rows

Assume full column support, $r=4,\ e=5,\ u\ge8$. Let $J$ be the three-space annihilating the vertical rows $\{h':(0,h')\in E\}$. By radial exchange the test lift is now given by a row map $K_1:J\to R^*$. The ambient radial equation $p^t C=K_1(x^t C)$ on $O^*\otimes J$ has rank $\dim(J+K_1J)$.

If $K_1J\subset J$, then $G^+$ has codimension at most one in the radial nine-space. An eigenrow supplies at least two independent supported tests on this row, contradicting §1. Otherwise the radial space has dimension eight and equals $G^+$. Again $K_1$ can have no eigenrow. Every $z\otimes v$ with $z\in Z,\ v\in J$ lies in that space. For any active position $i$, its output $W_i$ therefore satisfies

$$
W_i^t Z\subset\big((K_1-\mu_i\operatorname{incl})J\big)^\perp ,
                      \qquad \dim W_i^t Z\le1 .
$$

If $\operatorname{rank}W_i\ge2$, the maps $W_i^t A,W_i^t N$ are pointwise dependent with combined image of dimension at least two by full support. They are proportional. Hence a nonzero pencil member has image contained in $\ker W_i^t$, forcing rank exactly two for both and equality of these two-planes. There are at most two such pencil members by [Radial evaluations §4](radial.md), and at most eight original outputs on each resulting support plane. The active output rank sum is at most $38+16=54<4\dim L$, contradicting [Selection §1](selection.md).

## 5. Simultaneous saturation

Write $V_0=\{h':(0,h')\in E\}$, $J=V_0^\perp$ and suppose $r>\delta>0$, $u=4(4-\delta)-(r-\delta)$, $g=2(4-\delta)$. The radial equations on $O^*\otimes J$ have rank equal to the dimension of the image of $E$ modulo $V_0$ in both coordinates. This is at least $r-\delta$ by the first coordinate alone. Equality is forced, so $V_0\oplus V_0\subset E$. Changing $x$ to $x+t p$ takes each row pair to $(h+t h',h')$. For general $t$ the first projection still has rank $r$, and the vertical subspace remains $V_0$.

Thus $G_{0,t}=Z\otimes J$ throughout a general open set of this line. As in [Radial evaluations §4](radial.md), expansion of $(1+tT)^{-1}T$ on the words of these tests shows that all spectral projections are physical. The sum of the fixed supported test spaces contains $Z\otimes J$ and lies in $O^*\otimes J$. Hence $J$ itself is fixed, being the total row space of this sum. Moving $y$ shows that the sum contains $H_A\otimes J$, where $H_A$ is the total column space of the anchors. Full support would give $u\ge4(4-\delta)$, impossible. In deficient support $p|_{H_A}=\kappa x|_{H_A}$ since both kill $Z$ and general $x$ does not kill $H_A$. For tests $C\in H_A\otimes J$, radial exchange gives

$$
(x^t C)(B_p-\kappa B)^t=0,\qquad B\in F .
$$

The row $x^t C$ fills $J$. Thus the injective difference $B\mapsto B_p-\kappa B$ takes values in $Y\otimes V_0$, proving $f\le3\delta$.

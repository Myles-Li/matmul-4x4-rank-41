# The remaining cubic at simultaneous dimension sixteen

In [Comparing two radial parameters](parameters.md), a full orientation with $n\ge16$ required

$$
f=6,\quad r=e=3,\quad g=5,\quad n=16 .
$$

Here we exclude even $f=6,\ r=e=3,\ n=16$ without using $g$. All labels and spaces are as in [Radial evaluations](radial.md) with an original eligible pencil, two anchors and 38 active positions.

The paired rows are the graph of a map $L_1:H\to R$. The input space $F$ is cut out by three independent equations in $Y\otimes H$. At a given column $z\in Y$ they form a three-by-three matrix linear in $z$ acting on $v\in H$. Its kernel consists of the rows giving column-preserving pairs $z\otimes v,\ z\otimes L_1v$. The determinant is not identically zero by [Column-preserving input pairs §3](pure.md), which excludes a pair on every general column at $n=16$. Thus the column locus in $\mathbb P Y$ is a plane cubic.

We use complete irreducible curves of pairs $([z],[v])$ covering a component of this cubic. One can choose such a curve by taking the graph closure of a rational choice of nonzero kernel vector. At varying general flags we may also select supports on irreducible parameter strata dominating the flags. For instance, work over the algebraic closure of the general flag's function field and then spread out the finitely many choices. All support subspaces are taken from a finite fixed list.

## 1. A curve cannot have full physical support

Set $\mathcal Q=\mathcal N/V(Y\otimes R)$ of dimension four. At every pair, the map

$$
\Phi_{z,v}:L_z\longrightarrow\mathcal Q,\qquad
           M\longmapsto[D_M u],\qquad
       L_z=\{M\in L:Mz=0\},\quad u=D_X^{-1}V(z\otimes v)
$$

has rank four by [Column-preserving input pairs §1–2](pure.md). Its kernel $\mathcal P$ has dimension six. Write $D_M u=V(H_M)$ on this kernel. The space $U$ of physical second inputs supported on $I=\operatorname{supp}u$ contains all $H_M$. Write $H_0$ for the total column space of $U$. Suppose $H_0=K$ at the general pair on the curve. Then $M\mapsto H_M$ is injective there, since a matrix vanishing on the support kills $H_0$. The exchange proof in §3 of the same note gives, at these pairs,

$$
\Phi_{z,v}(M)=J_*(M t),\qquad
       \mathcal P=\{M\in L:M\langle z,t\rangle=0\},\qquad
       H_M\in\langle z,t\rangle\otimes R
\tag{1}
$$

for some $t\in Y$ independent of $z$ and isomorphism $J_*:O\to\mathcal Q$. The general-column hypothesis there served only for injectivity.

We recall the degree argument. Restricting first matrices to $Y$, the radial two-space is the kernel, and every map $Y\to O$ occurs. Thus $\Phi_{z,v}$ is a tensor in $\operatorname{Hom}(O,\mathcal Q)\otimes(Y/\langle z\rangle)$, computed by a bilinear expression in $z,v$ followed by projection in the last position. This uses a fixed section of restriction and a linear extension of the quotient projection as in §3 of the cited note. Its simplicity extends to every point of the curve by minors. Its first factor is projectively constant, since it defines a morphism with projective image missing the determinant hypersurface by rank four. Fixing its scale, we can take $t=t(z,v)$ bilinear by applying a linear functional taking value one on $J_*$ to the unreduced tensor.

Choose a volume form on $Y$. On the normalization of the curve the map

$$
\beta=[z\wedge t(z,v)]\in\mathbb P Y^*
$$

has degree $2d_z+d_v$ in the hyperplane class, with $d_z>0,d_v\ge0$ the degrees of the two projections, since the displayed coordinates have no common zero. Its image spans $\mathbb P Y^*$. Otherwise all planes contain some fixed $c\ne0$, giving the formula $[z\wedge c]$ generically, of degree at most $d_z$. This argument also excludes, without assuming $H_0=K$, a curve on which $\mathcal P$ generically equals the matrices killing a **fixed** plane $D\subset Y$ through $z$. Indeed the first formula in (1) with $\langle z,t\rangle=D$ follows directly from this kernel and rank four, and would make $\beta$ constant.

Choose three general pairs with independent $\beta_i$. Lift $J_*$ linearly to $k:O\to\mathcal N$. At each chosen pair use $M(d)|_Y=d\otimes\beta_i$, where $d\in O$. The row $r_i(d)$ of $H_{M(d)}$ on $t$ in the basis $z,t$ does not depend on radial extensions because both radial lifts have column $z$. It has rank at least two by injectivity on a six-space. For $a\in O$ choose $N(a)\in L_z$ with $N(a)t=a$ linearly. Then $k(a)-D_{N(a)}u=V(B_a)$ with $B_a\in Y\otimes R$, hence

$$
W D_{M(d)} k(a)=a\otimes r_i(d)+d\otimes h_i(a),
                  \qquad h_i(a)=\beta_i B_a .
$$

Subtract from $k(a)$ the physical word for the matrix with the three rows $h_i(a)$ in this covector basis. This produces a single lift $k_*$ satisfying

$$
W D_M k_*(a)=a\otimes r(M|_Y)
                         \qquad (M\in L).
$$

The radial matrices kill both parts of the corrected lift under decoding. For general $\beta\in Y^*$ the map $r_\beta:d\mapsto r(d\otimes\beta)$ has rank at least two.

Put $D=\ker(\beta:Y\to\mathbb C)$. There are at least $f-e=3$ independent pairs with both columns supported in $D$, since contraction by $\beta$ takes values in the paired-row space. Use $u=D_X^{-1}V(B)$ for any such pair, now allowing arbitrary rank. For $M(d)|_Y=d\otimes\beta$, the word $D_{M(d)}u$ belongs to $\mathcal N$ by the two radial decodings. Decompose it uniquely as $V(H_d)+k_*(A_ud)$ with $H_d\in Y\otimes R$. Diagonal commutation gives

$$
d'\otimes \beta H_d+(A_ud)\otimes r_\beta(d')
       =d\otimes\beta H_{d'}+(A_ud')\otimes r_\beta(d).
$$

Projection modulo $\langle d,d'\rangle$ for general $d,d'$ puts $A_ud$ inside that plane. Varying $d'$ shows that $A_u$ is scalar. This scalar is linear in $u$. Its kernel therefore has dimension at least two, and on that kernel the equation gives $\beta H_d=0$. The radial lifts are in $D\otimes R$ already.

This gives at least two physical multipliers on the general plane $D\subset K$, since general $Y$ and general $D\subset Y$ were free. Apply [Two physical multipliers §§2–3](intrinsic.md) with the slots reversed. To check the hypotheses directly, for general $D$ no anchor is supported there, so the first space killing it has dimension six. Any nonzero multiplier gives an injective map on that space. Otherwise its fixed total supported column space $D_*$ would satisfy $D\cap D_*\ne0$ by radial evaluation, and $D+D_*\ne K$ by the failed injectivity. A general plane avoids these simultaneous conditions for each of the finitely many $D_*$. Rank-one tangent directions are unrestricted. To ensure three evaluation coordinates in the derivative argument one can take a tangent $p\otimes h$ with $K/D\ni p$ general. Both anchor equations modulo $D$ cannot be supported on this general line. All other steps of the cited proof now apply, a contradiction.

## 2. The support hyperplane of each component

Every component is consequently a line $\mathbb P D$ with $D=Y\cap H_0$, for a fixed hyperplane $H_0=\ker h\subset K$. Indeed a proper fixed space meeting a general $Y$ in a curve must be a hyperplane. As $Y$ varies these columns are dense in $\mathbb P H_0$.

Use $I_1=I\cup\{\text{both anchors}\}$, $I_2$ its complement in the forty labels, and let $N$ be the common first kernel of $I_1$, of dimension $k$. Then $N\subset O\otimes h$, since it kills $H_0$, and $N$ is precisely the kernel of $M\mapsto H_M$ on $\mathcal P$. Write $s$ for the number of independent supported rows on general $z$, and $u_0=\dim U$. We have $s\ge2$ by eigenword avoidance and $u_0\ge3s$ by three independent general columns in $H_0$.

For $v_0$ complementary to $z$ in $D$, write $H_M=z\otimes a_M+v_0\otimes b_M$. The common-plane case was excluded in §1, so some $M\in\mathcal P$ has $Mv_0\ne0$. Exchange gives $(Mv_0)\otimes b_{M'}=(M'v_0)\otimes b_M$. Thus $\dim\langle b_M\rangle\le1$, and $6\le k+s+1$. The possibility $k\ge6-s$ was excluded for a hyperplane in [Column-preserving input pairs §2](pure.md), using the same original support and first kernel. Hence

$$
k=5-s,\qquad \dim(\mathcal P\cap L_D)=5,\qquad
             L_D=\{M\in L:MD=0\}.
$$

Indeed some $b_M\ne0$, so $M\mapsto Mv_0$ on $\mathcal P$ has rank one. On this five-dimensional intersection the lifts have columns on $z$ and supply all $s$ rows by dimension.

Put $b=12-u_0$. The same two substitutions give

$$
|I_1|\ge c(U)+4-k,\qquad |I_2|\ge4k+b ,
$$

using [the rectangular appendix](../rectangles/rectangle-bounds.md) and [the additional costs](rows.md). Thus $c(U)-u_0\le24-3k$.

* If $s=2$, then $k=3$, so $6\le u_0\le7$ by the eight-space bound. The space $U$ contains $H_0\otimes J_2$ for a fixed plane $J_2$. Indeed three independent general columns with their row planes give a six-dimensional direct sum. If the planes are distinct, choose two different ones first. The rows at a general fourth column meet the direct sum nontrivially, showing that the three planes have a common line. Varying the third column gives a fixed common line $j$. Modulo $H_0\otimes j$ the span has dimension at most four. A nonconstant remaining projective row is impossible. Two nonproportional rational coordinates $f_1,f_2$ on a general affine chart would give the two three-spaces $f_iH_0^*$ of scalar coordinates, meeting in dimension at most one since a ratio of independent linear forms determines them up to common scale. This proves the claim, including the case of equal planes. After one first pivot at most $40-(12+b)-1\le22$ terms compute on the full block $H_0\otimes J_2$. Since it costs at least twenty, their original output coefficients project to at most two dimensions off the row plane $J_2$. The cap is sixteen, a contradiction.
* If $s=3$, then $k=2,\ 1\le b\le3$. For $b=1,2$, at most $8+b$ labels restrict to rank $b$ on $H_0\otimes R$ by [Large row graphs §1](graphs.md), applied with the indices transposed. Thus $|I_2|=8+b$. This equality is impossible also at $b=3$. In fact after any choice of $b$ second pivots on $I_2$, the remaining eight outputs must span the full plane block of the products on $N$, and therefore all lie in it. By the eight-label cap at most eight indices can ever remain. The pivot basis must be unique, so every other second read restricts to zero on $H_0\otimes R$. This puts eight second reads on a line. At $b=3$ we must therefore have $|I_2|\ge12$. Here $u_0=9$, so comparing three independent columns and a general fourth gives $U=H_0\otimes J_3$ for a fixed row hyperplane. Two first pivots leave at most 26 original outputs on a block of cost at least 25. Their projections off the hyperplane span at most one dimension. The cap is 23. Indeed for 24 labels of projected rank one, the complementary 16 labels in (3) of the rectangular appendix leave at most four opposite restriction dimensions, since three input dimensions cost twelve. The 24 must handle at least an eight-space after one pivot, which is impossible. Projected rank zero has the smaller cap eighteen.

In these arguments the projection rank bound follows by projecting the product formula off its target row space. The scalar bilinear products span at least the stated cost, since a basis would suffice after changing output coefficients.

We have proved $s=4,\ k=1,\ U=H_0\otimes R$. The group $I_2$ thus consists of at least four original second reads with column direction $h$. Write $N=\langle a_0\otimes h\rangle$. The pure row on a general point of the line is unique projectively. Otherwise impose the vanishing of a second read nonzero on $H_0\otimes R$, choosing a general kernel row under this additional constraint. Its support is still contained in $I$. On this new family the total supported columns must contain $H_0$, as the columns sweep it, so the same argument would again give the full $H_0\otimes R$, a contradiction.

## 3. Simplicity and constant rows along the lines

A first-order solution transverse to one line is impossible. Take the column $z_\epsilon=z+\epsilon v_1$ with $v_1\in Y\setminus H_0$, $\epsilon^2=0$, at a general point of that line. Suppose there is a lift of the row $v$ as well. Write $u_\epsilon$ for its normalized word. Since $L$ maps onto $\operatorname{Hom}(Y,O)$, the first space killing $z_\epsilon$ is free of rank ten. The quotient map still has a unit four-minor, so its kernel lifts all six ordinary parameters. Physical lifts on this kernel have columns in $Y$ and obey exchange over the ring.

Lift $M_0=a_0\otimes h$ to $M_0+\epsilon M_1$ in this kernel, with physical lift $\epsilon H_1$. In particular $M_1 z=-M_0 v_1$. For $N'\in\mathcal P\cap L_D$, exchange to first order gives

$$
N'H_1=M_1 H_{N'}+M_0 H'_{N'}
$$

where $H'_{N'}$ is the first-order lift coefficient. Both right-hand terms have columns in $\langle a_0\rangle$, since $H_{N'}$ has columns on $z$. On $Y$ write $N'=d_{N'}\otimes h|_Y$, where the $d_{N'}$ span three dimensions by the two radial freedoms. Thus $h H_1=0$. But on any position $i\in I_2$, with second read $h\otimes b_i$, the word equation gives

$$
0=V_i(H_1)= a_i(M_0)a_i(X)^{-1}h(v_1)b_i(v).
$$

Those $b_i$ with $a_i(M_0)\ne0$ distinguish all rows since the product at $M_0$ has rank four and only these terms contribute. This contradicts $v\ne0$. The defining matrix of the cubic has corank one at this general point. A repeated line would give the prohibited solution by elimination on an invertible two-minor. The cubic therefore consists of three distinct lines.

Their hyperplanes $H_i=\ker h_i$ have disjoint outside groups of at least four second reads each. Every pair has at most eight labels by the plane cap, so each has exactly four and the three $h_i$'s are independent. The three lines in $\mathbb P Y$ form a triangle since general $Y$ misses the fixed triple intersection. At each vertex the limiting rows from the two adjacent lines are different. Indeed the projective rows extend along each line after removing common factors, and the quotient maps on the respective $L_D$'s retain rank at most one by closedness. The two $L_D$'s together span $L_z$ at the vertex by restriction to $Y$. If the rows agreed the quotient there would have rank at most two, contrary to rank four.

Consequently the three-by-three defining matrix has rank at most one at all three vertices. Since it has an invertible value, the three vertex matrices are rank one with independent factors on each side. Using those bases diagonalizes the matrix for all columns at this flag. The pure row is therefore constant on each component line at the flag.

## 4. A plane of exceptional columns

Select one of the three hyperplanes $H_0=\ker h$ for which $h$ is not in the common kernel of the original anchors. This is possible since the three $h_i$'s are independent. Fix the corresponding $D\subset Y$ and pure row $v$ at a general flag. The normalized word $u_z=D_X^{-1}V(z\otimes v)$ varies linearly on $D$, and the map $\Phi_{z,v}|_{L_D}$ is a linear pencil of generic rank one by §2.

If this pencil has fixed kernel, every $M$ in that five-space gives a physical lift on the column $z$ for all $z\in D$. By linearity the lift equals $z\otimes r(M)$ with the same row for every $z$, comparing two independent columns and their sum. These rows fill $R$ since the common kernel on the first matrices is one-dimensional. Each active second read then has rank at most one on $D$, by the coordinate identity

$$
V_i(z\otimes r(M))
                       =a_i(M)a_i(X)^{-1}V_i(z\otimes v).
\tag{2}
$$

As $D=Y\cap H_0$ varies generally, these reads all have rank at most one on $H_0$. The unrestricted product on $H_0\otimes R$ has second rank sum at least 48 by [Selection §1](selection.md), but the 34 active labels off the group and the two anchors give at most $34+6$.

Thus the pencil has fixed image line and two independent linear functionals by the rank-one sum criterion. It is nonzero at every projective parameter. Its common kernel has dimension four and contains $N$, and the preceding comparison gives a three-space $J_3$ of rows satisfying (2) throughout $D$. The variable five-dimensional kernel is the kernel bundle of a surjection $L_D\otimes\mathcal O\to\mathcal O(1)$ on $\mathbb P D$. Modulo the constant subspace $N$ it has rank four and degree minus one. The physical lift on it has columns on $z$ everywhere by closedness. The linear dependence on $z$ cancels the tautological column twist, giving a map of this quotient bundle into $R\otimes\mathcal O$. Its determinant is generically nonzero and has degree one. Thus there is a unique exceptional column $[z_*]$ where the map drops rank.

Call an active second read high when it has rank at least two on $H_0$. Each such read has rank two on general $D$, and its linear form $V_i(z\otimes v)$ is nonzero there by the actual support description. Its unique zero must be $[z_*]$. At any other zero all four physical rows are obtained on the column, forcing the rank-two map $V_i^t|_D$ to kill a nonzero vector. In particular the values of all high $V_i^t z_*$ are on the line annihilating $J_3$.

The exceptional column is rational in $y$ on a general chart. Choose a radial basis rationally by linear equations, and use a general constant change of that basis. All three component hyperplanes may be fixed on this chart, since they are chosen from a finite list and membership of a given line in the cubic is a closed condition. Its row is recovered by a kernel at a general column, and the exceptional column by a linear determinant. Its image closure in $\mathbb P H_0$ cannot be a point, since $z_*\in Y$ for general $Y$. If it is a curve, it is a projective line. Indeed incidence of its points with hyperplanes of $K$ is irreducible of dimension three by its plane fibers over the curve. The graph of the rational section is dense by dimension. Hence the general hyperplane meets the curve in just one point, and general sections are reduced in characteristic zero.

In this curve case write $P_0\subset H_0$ for the corresponding vector plane. At least one high read has rank two on $P_0$. Otherwise all active reads have rank at most one there. Omit the four group positions and use first extensions killing $P_0$ to cancel seven more positions, since the common first kernel of the 36 labels is exactly $N$ of dimension one inside this eight-space. The remaining at most 29 second reads have rank sum at most $29+2=31$, allowing both anchors rank two. This contradicts the required 32. By pointwise proportionality with the rank-two read on $P_0$, all high restrictions there are proportional. If instead $[z_*]$ is dense in $\mathbb P H_0$, the same pointwise test gives proportionality on $H_0$, hence on any chosen $P_0$. This conclusion includes the vacuous case of no high reads.

In both cases the four group positions together with the high reads project to at most one direction on $P_0\otimes R$. The ten-label cap off a support plane gives at most six high reads. Return to the full product on $H_0\otimes R$. The first extensions on $O\otimes h$ have rank three on the 36 positions since their kernel is $N$. By our choice of $h$ we can include at least one anchor among these three first pivots. After elimination the remaining 33 original second coefficients include at most six high active reads and one anchor, all of rank at most three there. Their rank sum is at most

$$
33+2(6+1)=47<48 .
$$

This final contradiction excludes the cubic and proves $n\le15$ in every full orientation.

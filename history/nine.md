# Nine inputs with four active terms

This appendix concerns exact decompositions of four-by-four matrix multiplication over an algebraically closed field of characteristic zero. A rational decomposition may first be extended to such a field. All directions are projective. We count the terms on which **one chosen input** has nonzero coefficient. This is a condition on the decomposition.

Here are the bounds and their scope.

| Hypothesis | Conclusion | Extent of the argument here |
|---|---|---|
| Ten distinct directions in one slot, each activating four terms | At least 48 terms | Proof in §1 |
| Nine such directions in one slot, with a rank-one point in their seven-dimensional orthogonal complement | At least 48 terms | Reduction and the classification needed in §2 |
| Nine such directions in each of two slots | At least 48 terms | Incidence argument, classification summary and the terminal family in §§3–5 |

The second and third rows summarize longer case analyses. The intermediate classification statements are identified below so that the scope of the short proofs is explicit. No result here asserts that an arbitrary decomposition has even one such direction. This appendix is independent of the argument about length 40.

## 1. A scalar identity and a bound of nine

Use the entrywise pairing and write

$$
\operatorname{tr}(XYZ)=\sum_{s=1}^R
       \langle A_s,X\rangle\langle B_s,Y\rangle\langle C_s,Z\rangle .
$$

Discard zero summands. The matrix rank of the slice at $X$ is $4\operatorname{rank}X$, as is seen by letting $Y$ vary and pairing $XY$ with $Z$. Hence a nonzero $X$ activating just four terms has the form $x y^t$. In these terms

$$
B_s=y t_s^t,\qquad C_s=p_s x^t.
$$

Indeed the rank-four slice is $y^tYZx$. Both sets of four factors must span its full row and column spaces. After absorbing the first coefficients, $t_s,p_s$ form dual bases. Even a single active label therefore determines both direction factors. Distinct inputs of this type have disjoint supports and are linearly independent, by evaluation of their first coefficients.

For $p$ such inputs let $D=\{W:x_j^t W y_j=0,\ 1\le j\le p\}$, with $d=\dim D=16-p$. Rearranging the coefficient identity gives

$$
\sum_s A_s\otimes C_s W B_s=W\otimes I_4 .
               \tag{1}
$$

For example, the coefficient of $W_{\ell m}$ in output entry $(i,j;k,h)$ on the left is $\sum_s(A_s)_{ij}(C_s)_{k\ell}(B_s)_{mh}
=\delta_{i\ell}\delta_{jm}\delta_{kh}$. On $D$ each of the $4p$ designated summands vanishes. Every remaining $A_s$ lies in $D$, and they span it. Contracting the first factor shows that the maps $W\mapsto C_s W B_s$ span a space containing

$$
\mathcal S_D=\{W\mapsto f(W)I_4:f\in D^*\}.
$$


If $d\ge5$, this requires at least $d+2$ maps. No nonzero product map $W\mapsto C_s W B_s$ on $D$ can take values only in the line of $I_4$. An invertible value would require both outside matrices invertible, making the map injective. Thus $d$ maps cannot suffice. With $d+1$ maps they must be independent, and after scaling they have the form $F(W)+t_i(W)I_4$, $0\le i\le d$. The $t_i-t_0$ for $i>0$ form a basis of $D^*$. For singular $W$ all these matrix products are singular, so the numbers $-t_i(W)$ are eigenvalues of $F(W)$. There are at most four distinct values. Each partition into at most four equal-value classes defines a subspace of dimension at most three in the difference coordinates. A general two-plane in $D$ misses every one of these finitely many subspaces away from zero. But the determinant on that plane is a homogeneous binary quartic and has a nonzero zero, including when it vanishes identically. This is impossible.

Taking $p=10$ gives $R\ge40+6+2=48$. Cyclic symmetry gives the bound of nine per slot for $R\le47$. At $p=9$ the remaining problem involves at most eleven maps on a seven-space.

## 2. One slot and a rank-one point in the complement

For nine directions the following condition is directly testable.

$$
D\text{ contains a nonzero rank-one matrix}
 \quad\Longleftrightarrow\quad
 \exists S\subset\{1,\ldots,9\}:
 \dim\langle x_j:j\in S\rangle\le3,\quad
 \dim\langle y_j:j\notin S\rangle\le3 .
 \tag{2}
$$

Indeed $W=uv^t$ satisfies the equations precisely when $(x_j^tu)(v^t y_j)=0$ for each $j$. The test needs only the two ranks for each subset.

The longer classification used here gives the following **rank-one complement bound**. If $\dim D=d\ge7$ and $D$ contains a rank-one point, a space spanned by maps $W\mapsto C_i W B_i$ and containing $\mathcal S_D$ has dimension at least $d+5$. It suffices to treat $d=7$, since restriction to any seven-space containing the point loses at least $d-7$ independent scalar maps. Applied to (1) this gives $36+12=48$ terms under (2).

Here is the reduction and an inventory of the classification steps needed for this bound. Assume $d=7$, take a basis of $n\le11$ maps from the given family, and fix $Z=uv^t\in D$ of rank one. The evaluation space at $Z$ has dimension $h$ with

$$
4\le h\le n-6\le5.
$$

It contains the identity and is generated by matrices of rank at most one. The evaluation kernel contains the six independent scalar maps vanishing at $Z$.

**The transverse section.** Restricting $W$ to $\ker v^t$ and projecting modulo $u$ loses exactly the line of $Z$ in $D$. Otherwise $D$ also contains an independent $Y=u'v^t+u(v')^t$. Restriction to $\langle Z,Y\rangle$ loses five scalar maps, so a basis of at most six restricted products suffices. Write their values at $Z$ as $c_i b_i^t$ with $c_i=C_i u$, $b_i^t=v^t B_i$. Take a combination supported on $J$ giving zero at $Z$ and $I_4$ at $Y$. If the two factor spans on $J$ have dimensions $a,b$, then $|J|\ge a+b$, since the middle diagonal matrix of nonzero coefficients is invertible and the product vanishes. Projecting away these two spans on the respective sides kills every summand at $Y$, hence kills $I_4$ under the two projections together. Now use a combination giving $I_4$ at $Z$. Outside $J$ its projected factors span dimensions $4-a,4-b$ since each single projection has that rank. Their jointly projected product is zero, so at least $8-a-b$ further terms are needed. The total of eight is impossible.

In coordinates $Z=E_{11}$, the lower three-by-three block therefore ranges over a six-space $E$. Two further inputs of the classification are uniqueness of the rank-one point in $D$ under the eleven-map assumption and the following rigidity statement. If two products differ by $f(W)I_4$ with $f\ne0$, both vanish at $Z$ and each is $f(W)$ times a fixed matrix. The proof of rigidity uses the six-space $\ker f\subset D$ and the ranks of the combined left and right factors of the two products. Each combined inner dimension must be two. These steps and the detailed exclusions in the table are part of the longer proof.

| Evaluation data | Remaining analysis |
|---|---|
| $h=5$ | $n=11$ and the evaluation kernel consists of scalar maps. There are no zero or proportional evaluations by rigidity. The alternatives are nine points on a smooth conic in a two-by-two block, nine on two meeting lines, or eight on one line. The exclusions use three-by-three compressions, their rank constraints and interpolation on the conic or lines. |
| $h=4$ | Four independent nonzero evaluations can be scaled and conjugated to the four diagonal units, since they sum with suitable weights to $I_4$. Every other nonzero evaluation repeats a direction. Rigidity excludes $n=10$, so $n=11$ and the kernel has just one dimension modulo scalar maps. |
| $h=4$, one zero evaluation | Excluding any group of size at least four leaves $(3,3,3,1)$ and $(3,3,2,2)$. The two projections of the rank-one section of $E$ are described by ternary cubic determinants, which can vanish identically. The exclusions require controlling both fixed-factor lines and rank drops at intersections. |
| $h=4$, no zero evaluation | With the same bound of three per group this leaves $(3,3,3,2)$. The proof separates fixed-factor lines from the case without them. The latter uses the three-dimensional unital algebras from active triples and treats repeated factors and rank-one equations in $E^\perp$ separately. |

For example, the three alternatives at $h=5$ follow by expressing each extra evaluation in a basis of five. In a minimal relation of size $m$ thus obtained, the left and right factors have dimensions $a,b$ with $a+b\le m$ and $a,b\ge m-2$, since $6-m$ unused basis vectors must complete both spans to dimension four. Thus $m=3$ or $4$. Four forces a two-by-two block and two singletons. Three gives a line of rank-one matrices. There is at most one pair of basis vectors with the same left factor and at most one pair with the same right factor. If both pairs occur they must meet, since otherwise every sum has rank at most three. Meeting pairs also give the two-by-two block. In the block the rank-one condition is a conic, possibly split.

At $h=4$ two zero evaluations are impossible by rigidity. Their difference after scaling is $f(W)I_4$, and they both vanish wherever $f$ does. Choose a nonzero rank-one $X\in E$ whose lift with first entry zero lies in $\ker f$. Such a point exists because the projective rank-one locus in $M_3$ has dimension four, and there are at most four linear conditions. Every evaluation-kernel map is now scalar at this lift. A zero-evaluation product has rank at most three there. A difference within a normalized group, with its distinguished output row and column deleted, is a difference of two products on $X$, hence has rank at most two. All these scalar values must vanish. These maps span the evaluation kernel, contradicting the six scalar reads separating $E$. Throughout this count a zero evaluation refers to a basis map, so it cannot be an identically zero map.

## 3. Two slots and the incidence grid

Suppose there are nine such inputs $X_a=u_a v_a^t$ and nine $Y_b=q_b w_b^t$ in two slots, and $R\le47$. Use the bound of §2 on each complement. Every plane in projective three-space contains at most five of the $v_a$, counting multiplicities. Otherwise the remaining at most three $u_a$'s lie in a plane and (2) applies. The same applies to the $q_b$'s and to the two outer arrays.

Join $a,b$ if their active supports intersect. A common term has third factor proportional to $w_b u_a^t$. There can be at most one, because each four-term slice has independent third factors. Contracting both inputs yields $(v_a^t q_b) w_b^t Z u_a$, so adjacency is equivalent to $v_a^t q_b\ne0$. Every vertex thus has degree at least four and at most four. In particular the same 36 labels are used on both sides, and every chosen plane $q_b^\perp$ contains precisely five chosen points.

The repeated-point part of the incidence classification excludes repetitions among the $v_a$'s and among the planes. It also uses the dual-basis conditions on degree-four neighborhoods and the ranks of the restricted products. One must retain multiplicities until that exclusion. Here is the rest of the grid argument, assuming distinctness.

Five collinear points on either side are impossible because adding any further point produces a plane with six points. A line with four points would have to lie on $h$ chosen planes with $20\le 4h+(9-h)$, so $h\ge4$. By duality $h\le4$. The five remaining planes each contain at least four of the five outside points. If they omit at least three different outside points, three such planes have pairwise intersection lines each containing at least three outside points, with at least two in common between any two lines. The lines coincide and contain all five outside points. If at most two points are omitted, at least three outside points lie on five planes, giving five collinear dual points. This rules out four collinear points on either side.

A three-point line lies on exactly three chosen planes since $15\le3h+9-h$ and $h\le3$. A point on three such lines would lie on at least $9-3=6$ planes. Thus if there are $d$ three-point lines then $3d\le18$. Count pairs of planes meeting in exactly $j$ points by $n_j$. Any two five-subsets of nine intersect, so

$$
n_1+n_2+n_3=36,\qquad
  n_1+2n_2+3n_3=9\binom52=90,\qquad n_3=3d.
$$

This forces $18=n_3-n_1\le3d\le18$. Each point is on two of the six lines. Form a graph with the lines as vertices and the points as edges. It is simple, cubic and triangle-free since three lines forming a triangle would be coplanar with six chosen points. It must be $K_{3,3}$. Dually each chosen plane consists, on the nine points, of a row and a column of the resulting grid.

The three row lines are pairwise skew. Two of them already span all nine points by the columns, and the points span four vector dimensions. Use the first two row spaces as complementary summands and identify them by the third, which is the graph of an isomorphism. The column incidences now give, up to bases and rescaling,

$$
v_{ij}=V_i\otimes V_j,\qquad q_{ij}=Q_i\otimes Q_j,\qquad
 V_0=(1,0)^t,\ V_1=(0,1)^t,\ V_2=(-1,-1)^t,\quad Q_i=(-V_{i,2},V_{i,1})^t,
$$

where the two components in the rotation are numbered 1 and 2. Two cells are adjacent exactly when both indices differ. Every two-by-two subgrid of each outer array $u,w$ is a basis.

## 4. What the outer-array classification must exclude

For each adjacent $a,b$, let $p_{ab}$ be dual to $u_a$ in the four neighbors of $b$, and $r_{ab}$ dual to $w_b$ in the four neighbors of $a$. The term on the edge is

$$
\frac{p_{ab}q_b^t}{v_a^tq_b}\otimes v_a r_{ab}^t\otimes w_b u_a^t.
 \tag{3}
$$

This follows by contracting against the two families of inputs and using the dual bases. Subtract (3) on all 36 edges from the trace tensor. The residual tensor has first and second spans of dimension seven by (1). Let $h$ be the dimension of its third span. The residual budget is eleven terms.

Mark an outer row or column if its three points are collinear. Encode its six marks by bits of weights $1,2,4$ for rows and $8,16,32$ for columns. The longer classification bounds the kernel of contraction in the third slot, of dimension $16-h$, from the local four-edge equations and their row and column sums. It then counts relations on the outputs of a shortest residual decomposition in its actual spans. Each marked group gives a rank-two slice. If its active terms do not all have the required opposite two-dimensional support, projection modulo that support gives an output relation. This argument must allow changes of basis among the simple two-factor products.

Up to symmetries the successive counts of possible pairs of masks are $26,20,9,6$, and the counts including $h$ are $44,30,15,11$. The last six necessary possibilities are

| Masks | Possible $h$ |
|---|---|
| $1,1$ | 10 or 11 |
| $3,3$ | 9 or 10 |
| $7,3$ | 9 |
| $9,9$ | 9 or 10 |
| $11,11$ | 8 or 9 |
| $27,27$ | 7 or 8 |

The remaining inputs of the classification are the exclusions down to $h=7$ and the normal form below. The exclusions use projections along common groups, copies of the two-by-two product requiring seven terms, and the output relations. In particular the two-row, one-column case at $h=8$ requires counting three disjoint blocks of sizes at least $4,4,3$ and examining equality. Adding the ranks of two projected tensors is generally invalid.

At $h=7$ the normal form has the same first eight entries in the two outer arrays. For the coordinate basis $a,b,c,d$ they are

$$
\begin{pmatrix}
 a&b&a+b\\ c&d&c+d\\ a+c&b+d&x
 \end{pmatrix}, \qquad
 x=(1,t,-t,-1)^t\text{ in }u,\quad
 x=(t,1,-1,-t)^t\text{ in }w,\quad t(t-1)(t+1)\ne0.
$$

In this normalization the two last entries $x,y$ obey $x_0+x_3=x_1+x_2$ and the analogous equation for $y$, with all $x_i y_i$ equal and nonzero by the four matched axes. If the common sum for $x$ were nonzero, the reciprocal equation would also force $x_0x_3=x_1x_2$, giving another marked row or column. This explains the opposite coordinate pairs in the displayed parameterization.

## 5. A uniform certificate for the last seven-dimensional family

Number matrix coordinates from 0 to 15 in row-major order. In the residual tensor retain the coordinates

$$
(1,2,3,6,7,9,11),\quad (0,1,2,4,5,8,10),\quad
          (1,2,3,6,7,9,11)
$$

in the respective slots. Multiply by $t$ to obtain $G\in A\otimes B\otimes C$, all dimensions seven. We show directly that $G$ needs at least twelve terms.

For $P:C\to W$ with $\dim W=5$, consider the exterior flattening

$$
A^*\otimes\Lambda^2W\longrightarrow B\otimes\Lambda^3W,\qquad
 \lambda\otimes\omega\longmapsto
 \sum_{i,j,k}G_{ijk}\lambda(e_i)e_j\otimes(Pe_k\wedge\omega).
$$

Use the particular map

$$
P_0c=(c_0-c_5,\ c_1+c_4-c_5,\ c_2+c_4-c_5,\ c_3-c_4,\ c_4-c_5+c_6)^t.
$$

List input pairs $(I,i)$ by lexicographic two-subsets of $0,\ldots,4$, then $i=0,\ldots,6$. List output pairs $(J,j)$ similarly for three-subsets. Delete inputs $21,36,67,69$ and outputs $29,44,61,66$. The resulting determinant is

$$
t^{56}(t-1)^8(t+1)^{12}.                 \tag{4}
$$


The [arithmetic check](verify_nine.py) evaluates (4) as follows. Begin with $t$ times the indicator of the trace index equalities in the retained coordinates, and subtract $t$ times (3) using the inverses of the local four-by-four matrices of neighbor rows. In each local determinant only the last grid entry can vary. The determinants are nonzero constants or constant multiples of $t,t-1,t+1$, as is checked by expansion. Each resulting entry of $G$ is a polynomial of degree at most two. One check is to interpolate at $2,3,4$ and compare all entries at the integers $2,\ldots,14$. After multiplying by $[t(t-1)(t+1)]^2$, the differences have degree at most eleven by the adjugate formula. There are 53 nonzero entry polynomials. Put zero in the flattening unless $I\subset J$. For $J\setminus I=\{r\}$ use

$$
(-1)^{|\{a\in I:a<r\}|}\sum_k(P_0)_{rk}G_{ijk}.
$$

The degree bound on the minor is 132. Computing the determinant of the polynomial matrix specialized at every integer from $-66$ through $66$ gives (4) at all 133 points, hence identically. Specialize the polynomial entries even at the three excluded parameters.

Every simple term contributes rank at most $\binom42=6$. If eleven terms sufficed, equality would hold for any $P$ for which this minor is nonzero. The images of the eleven summands would then be in direct sum, so the kernel of the flattening would be contained in the kernel of every term. The same holds for the dual map.

For a first-slot slice with output plane $H=\langle z_1,z_2\rangle$, the input consisting of its slice functional tensored with $Pz_1\wedge Pz_2$ is in the kernel. Thus every third factor $c_s$ active on this slice satisfies $Pc_s\wedge Pz_1\wedge Pz_2=0$. This holds on a nonempty open set of $P$, hence for every $P$, forcing $c_s\in H$. The dual exterior pairing gives the identical statement for a second-slot slice.

Direct substitution in (3) gives these output planes in the seven retained coordinates. Each pair of vectors spans the plane indicated.

| First coordinate | Plane | Second coordinate | Plane |
|---|---|---|---|
| 0 | $e_5,e_0$ | 2 | $e_5,e_6$ |
| 1 | $e_3,e_1$ | 1 | $e_3,e_4$ |
| 4 | $e_2-e_5,e_4+(t+1)e_5$ | 3 | $e_2-e_5,t e_1+(t+1)e_2$ |
| 6 | $e_2-e_3,e_6+(1-t)e_3$ | 5 | $e_2-e_3,t e_0+(t-1)e_2$ |

The two planes in each row meet in a line. Planes in different rows have zero intersection. These tests can be made by taking minors of the displayed vectors, using $t(t-1)(t+1)\ne0$. The union of the active labels in each row therefore spans a three-space of third factors and uses at least three labels. The four unions are disjoint. This gives at least twelve terms, contradicting the budget of eleven.

## 6. The unresolved one-slot case

When (2) fails, a useful special case is that a single invertible linear map sends each $y_j$ to the line of $x_j$. In suitable bases the nine outer products are then symmetric, so $D=\mathfrak{so}_4+\langle N\rangle$ with $N$ nonzero symmetric. The absence of rank-one points is equivalent to $\operatorname{rank}N\ge3$, since quadratic forms of rank at most two split into linear factors over the algebraic closure.

For this symmetric case the further partial results concern the relation space $R_0=\{z:\sum z_i A_i=0\}$ of the residual first factors in (1). Its dimension is $n-7\le4$, with $n$ the residual length. The coordinate forms $r_i\in R_0^*$ must lie on a nonzero homogeneous quadric. The argument uses $P_i=C_i^t a\wedge B_i b$ on skew inputs. When $a^tb=0$, each component vector of the $P_i$'s belongs to $R_0$. If the $r_i^2$ spanned the full symmetric square, polarizing the decomposability equation would give $P_i\wedge P_j=0$ there for every pair. The additional determinant lemma needed here says that if

$$
\det[L_1a,L_2a,R_1b,R_2b]=(a^tb)(a^t M b)
$$

then $\operatorname{tr}M=0$. Applying this to the pairs, dividing by $a^tb$ and taking the trace in $a,b$ in (1) forces $\sum_k P_i(e_k,e_k)=0$ for every $i$. Their weighted sum in (1) instead gives four times the inclusion of the skew space. For eleven residual terms a further study of the two families of planes excludes a unique nonsingular quadric. Several quadrics, a unique singular quadric and residual lengths below eleven are not disposed of by that argument.

The symmetric hypothesis does require extra information. For $j=1,\ldots,9$, take

$$
x_j=(1,j,j^2,j^3)^t,\qquad y_j=(1,j^2,j^4,j^6)^t .
$$

Every four on either side are independent, so (2) fails. The nine products are independent by the Vandermonde minor with exponents $0,\ldots,8$. If an invertible map carried all $y_j$ to the corresponding lines, the first two components $p(t),q(t)$ of its value on $(1,t^2,t^4,t^6)^t$ would satisfy $q(t)-tp(t)=0$ at nine values. This polynomial has degree at most seven, so it vanishes identically. Evenness forces $p=q=0$, impossible. These are geometric data only. They supply no residual products satisfying (1).

Thus a single slot with nine directions and rank-one-free complement remains open in general. The estimates also leave decompositions with at most eight such directions in each slot, including those with none.

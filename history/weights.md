# Signed determinants and generic diagonal weights

This appendix studies two tests for exact four-by-four matrix multiplication. The first associates a generic skew rank $k$ to a common basis of two lists of linear forms. For a span of 47 independent products representing multiplication, the argument below proves **$19\le k\le31$** at every common basis. The second uses exact cancellation in signed determinants. It gives a criterion for rational multiplication with at most 47 products, independent of the value of $k$.

Neither test here settles the existence of a 47-term formula. Section 4 separates the longer case calculations from the results proved in this appendix. Sections 5 and 6 explain the quantitative gap between a bound on $k$ and a bound on tensor rank. The arguments concern exact rank. We work over the rationals or the complex numbers, specifying the field when it matters.

## 1. Coordinates and the two ranks

Choose two slots of the trilinear form $\operatorname{tr}(XYZ)$. By cyclic permutation and transposition take them to be the $X,Y$ slots. A list of products $a_i(X)b_i(Y)$ can compute $XY$ with linear output combinations precisely when its span $E$ contains all sixteen scalar coordinates of $XY$. Regard products as rank-one matrices $a_i b_i^t$ in the tensor product of the two dual spaces. The scalar slice $\operatorname{tr}(XY)$ has rank sixteen. Cauchy–Binet applied to an expression for this slice gives a set of sixteen labels on which both lists are bases. Call this a common basis.

Dependent products may be discarded after recombining the outputs. Conversely an independent list can be enlarged to any desired size up to 256 by adding matrix units outside the current span. These added products can have zero output coefficients. In particular the existence problem at length at most 47 allows us to work with 47 independent products. This convention matters in converting weight exclusions back into length bounds.

Use the two bases of forms at a common basis for coordinates. Its products are the diagonal units. The dual bases of actual matrix inputs are denoted by $X_i,Y_j$, so that the $(i,j)$ coordinate of a slice is the corresponding scalar test on $X_iY_j$. Write $S$ for $E$ with the diagonal deleted. If $\dim E=r$ then $d=\dim S=r-16$. Usually $d=31$ below.

For independent variables $t_1,\ldots,t_{16}$, write $T=\operatorname{diag}(t)$ and define

$$
\Phi_t(M)=MT-TM^t,\qquad
  k=\operatorname{rank}_{\mathbb F(t)}(\Phi_t|_S),\qquad m=d-k.
$$

We call $k$ the generic weight. It is the maximum skew rank on nonzero scalar weights, by specialization of a nonzero minor over an infinite field. Rescaling the second physical basis permits replacing $M$ by $MT$ throughout, including in the target slices. For any fixed nonsingular diagonal $D$, both the weights $T$ and $DT$ attain the generic rank simultaneously on a nonempty open set. This follows by multiplying two nonzero minor polynomials and all the variables.

When the entries of $D$ are distinct, the two maps at $T,DT$ are jointly injective off the diagonal. On every pair of opposite entries their two equations have nonzero determinant. Hence $\lceil d/2\rceil\le k\le d$. The value can depend on the common basis. Multiplying all first or all second coordinates by fixed invertible diagonal matrices does not change the generic rank, by diagonal congruence and reparametrization of $t$.

Another useful test works for *every* ordering of the sixteen coordinates. The restrictions to $S$ of the entries $M_{ij}$ pointing forward in that order span at most $k$ dimensions. Set $t_i=z^{a_i}$, where $a_i$ is the position in the order. For $a_i<a_j$ divide $t_j M_{ij}-t_i M_{ji}$ by $t_j$ and specialize $z^{-1}$ to zero. A nonzero minor of the resulting entries certifies one before specialization.

## 2. The derivative and two counts

Suppose $m>0$, and write $K=\ker(\Phi_t|_S)$ over $\mathbb F(t)$. On this kernel put

$$
h_{ij}(M)=t_jM_{ij}=t_iM_{ji}\qquad(i<j).
$$

The unordered pair $ij$ is active when $h_{ij}$ is nonzero as a functional on $K$. Let $S_0\subset S$ be the constant subspace supported on active pairs, in both directions, and let $l=\operatorname{codim}_S S_0$. More generally take a constant subspace $W\subset S_0$ whose scalar extension contains $K$, and put $L=\operatorname{codim}_S W$.

**Derivative count.** Differentiate any rational vector $M\in K$ with $\sum_i z_i t_i\partial_{t_i}$. Its derivative still belongs to $W$ after scalar extension, since $W$ is defined by constant equations. The differentiated kernel equation shows that $\Phi_t(W)$ contains every vector

$$
(h_{ij}(M)(z_i-z_j))_{i<j}.
$$

Their span has dimension equal to the rank of the nonzero simple tensors

$$
h_{ij}\otimes(e_i-e_j).                         \tag{1}
$$

This can be seen by writing the coefficient matrix of the bilinear expression in $M,z$. No assumption of a constant kernel is needed.

Group the tensors in (1) by the equivalence relation generated by membership in a common minimal linear dependence. Singletons are allowed. The spans of the resulting blocks are in direct sum. Each block has a connected underlying edge graph, since disjoint vertex sets give a direct sum in the second factor. For block $b$, let $n_b$ be its number of vertices and $m_b$ the rank of its first factors. Its second factors span $n_b-1$ dimensions.

Here is a proof of the connected simple-tensor bound used in this count. A connected list with factor dimensions $a,b$ spans at least $a+b-1$ dimensions. Induct on its length, starting with a single tensor. Remove one tensor $z$ from a longer connected list. The remaining span is unchanged, and $z$ has nonzero components $Z_i$ in all $q$ remaining connected spans, or the original list would split. Write $a_i,b_i$ for the corresponding factor dimensions. In the formal direct sums of the factor spaces, $\operatorname{diag}(Z_i)$ has rank at least $q$. Mapping both factors to their original spaces gives the rank-one tensor $z$. Thus

$$
\left(\sum a_i-a\right)+\left(\sum b_i-b\right)\ge q-1.
$$

Add the inductive bounds on the remaining components. This proves the claimed inequality. It is the two-factor case of the splitting bound of Lovitz and Petrov, and also follows from the product-code dimension bound of Mirandola and Zémor.

Put

$$
\delta=\sum_b m_b-m,\qquad c=\sum_b(n_b-2),\qquad
       s=d-L-2m-\delta-c .
$$

Then $\delta\ge0$ because the active coordinates determine a kernel vector. The connected bound and rank-nullity on $W$ give

$$
d-L\ge m+\sum_b(m_b+n_b-2)=2m+\delta+c.             \tag{2}
$$

In particular $s\ge0$.

**Physical output count.** In $S/W$ choose a basis from the projections of the original products. Subtract suitable multiples of those $L$ products from the target slices. The residual off-diagonal parts lie in $W$. Let $P$ be the span of the corresponding $L$ output matrices. Modulo $P$, every inactive entry vanishes, and any linear relation on entries of $W$ holds for the corresponding off-diagonal products $X_iY_j$. Always $\dim P\le L$.

Choose one column $p_i$ of each $X_i$ such that the sixteen matrices keeping just those columns are still independent. A nonzero term in the multilinear expansion of the basis determinant supplies this choice. For each of the four column positions, the four selected vectors form a basis. Thus the four spaces $p_i\otimes\mathbb F^4$ in each group span the whole output. Each is contained in the output of row $i$. If $u_i$ is the dimension of this subspace modulo $P$, then $\sum_i u_i\ge64-4L$.

Let $r_{ib}$ be the span dimension of row $i$ in block $b$, modulo $P$, taking zero when $i$ is absent. Each diagonal entry can add only one dimension. Thus $u_i-1\le\sum_b\min(3,r_{ib})$, since $u_i\le4$. Consequently

$$
48-4L\le\sum_{i,b}\min(3,r_{ib})
               \le\sum_b n_b\min(3,n_b-1).                            \tag{3}
$$

The same inequalities hold by columns, using rows of the $Y_j$. A missing edge in a four-vertex block costs at least two in its last upper bound. Equality between the extremes of (3) forces every full four-vertex contribution to use three independent entries at each vertex, with no other block sharing that vertex.


## 3. A complete exclusion through weight 18

Take $W=S_0,\ L=l,\ d=31$. Write

$$
p=\sum_b(m_b-1),\qquad
       G(n)=n\min(3,n-1)-2-4(n-2).
$$

The number of blocks is $m+\delta-p$. Substitution into (3) using (2) yields

$$
6m-76+2\delta+2p+4s\le\sum_b G(n_b).                       \tag{4}
$$

The unused margin here bounds all losses in (3) in either orientation. The values of $G$ at $2,3,4,5$ are $0,0,2,1$, and $G(n)=6-n$ for $n\ge6$. For $k\le17$, we have $m\ge14$ and $c\le31-2m\le3$. The right side is at most $c$, while the left is at least eight. This excludes those weights.

At $k=18$ we have $m=13,\ c\le5$, and $\sum G\le4$, since each four-vertex block costs two in $c$ and each five-vertex block costs three. Hence $s=0,\ \delta\le1$, and the margin is at most two.

**When $\delta=0$.** The kernel projects onto the full direct sum of its separate block projections. For each block let $V_b\subset S_0$ be the subspace supported solely on that block. Applying the derivative argument to the independently supported kernel vectors gives $\dim V_b\ge2m_b+n_b-2$. Since $s=0$, equality holds throughout and $S_0=\bigoplus V_b$.

There is a complete four-vertex block with $m_b=1$. At least one four-vertex block is needed by (4). With just one, the right side is at most three, forcing $p=0$ and preventing a missing edge. With two, each failure of completeness costs at least two in (3), and each failure of $m_b=1$ costs at least two via $2p$. At most one block can fail.

For the chosen block $\dim V_b=4$. A generator $M$ of its local kernel has all twelve entries nonzero. The ratios $M_{ij}/M_{ji}=t_i/t_j$ recover three algebraically independent ratios of vertex weights. Thus the three projective coordinate ratios of $M$ in a constant basis of $V_b$ are algebraically independent. Every homogeneous polynomial identity with constant coefficients holding at $M$ holds throughout $V_b$. In particular the coordinate forms $f_{ij}$ on $V_b$ satisfy

$$
f_{ij}f_{jk}f_{ki}=f_{ji}f_{kj}f_{ik}.
$$

Unique factorization pairs proportional forms. Opposite entries never pair, by the variable weight ratio. The two possible permutations therefore identify either the two outgoing forms at each vertex or the two incoming ones. The three directions in a triangle are distinct, again since opposite forms cannot be proportional.

Adjacent triangles cannot use different choices. If $123$ uses outgoing forms and $124$ incoming forms, then $f_{13}\parallel f_{12}\parallel f_{42}$ and $f_{23}\parallel f_{21}\parallel f_{41}$. An outgoing choice on $134$ makes $f_{14}\parallel f_{13}$, violating distinctness in $124$. An incoming choice makes $f_{31}\parallel f_{41}$, violating distinctness in $123$. Thus all triangles agree. In one of the two orientations the block supplies at most four in (3) instead of twelve. The margin is at most two, a contradiction.

**When $\delta=1$.** Equality in (4) forces $p=0,\ c=4,\ l=0$. There are two complete four-vertex blocks and twelve singletons. The four-vertex blocks share no vertices with other blocks, by equality in (3). Each row there uses only the diagonal and three neighbors. Its true dimension is $4\operatorname{rank} X_i$, so $X_i$ has rank one. Likewise $Y_j$ has rank one. Write $X_i=p_i u_i^t,\ Y_j=v_j q_j^t$ on the block. Each off-diagonal triple in a row or column is independent. Thus any three of the $p_i$ are independent, and the off-diagonal outputs from three such rows span at least nine dimensions.

The projection of $K$ onto its fourteen one-dimensional block images is a hyperplane. Forget a block with nonzero coefficient in the defining equation. The other thirteen projections are then independent. In the corresponding projection of $S_0$, each retained block supports at least $n_b$ dimensions by differentiation of a kernel vector separately supported there. At least one four-vertex block remains. The twelve other retained blocks require at least 24 dimensions in the kernel of projection onto it. Its own projection therefore has dimension at most $31-24=7$. Since $l=0$, this bounds the true off-diagonal output span, contradicting nine.

This completes the proof of $k\ge19$.

## 4. What the higher case calculations measure

The most useful numerical distinction is between the nullity $m=31-k$ and the codimension $L$. Equation (2) gives $L\le2k-31$ while $m>0$. The smallest constant space containing $K$ is obtained by intersecting the kernels of all constant linear forms vanishing on $K$. Any intermediate $W$ between that space and $S_0$ preserves the kernel and the derivative estimate. Its codimension can exceed $l$. Statements specifically about the coordinates outside the active graph still use $l$.

The table records the extent of the separate case calculations. **Only the exclusions through 18 are proved above.** The reported longer exclusions through 21 and the partial results at 22 are not used as lemmas in this appendix or as inputs to the rank bound.

| $k$ | $m$ | Upper bound on $L$ | Extent of the calculation |
|---:|---:|---:|---|
| 16, 17 | 15, 14 | 1, 3 | Excluded by (4) |
| 18 | 13 | 5 | Excluded by the two equality arguments |
| 19 | 12 | 7 | Separate case analysis reports exclusion through the final seven zero-codimension block patterns |
| 20 | 11 | 9 | Separate analysis reports exclusion, using joint restrictions to rows and columns and six final patterns at codimensions one and two |
| 21 | 10 | 11 | Separate analysis reports exclusion over codimensions zero through eleven, using intermediate constant subspaces for the small codimensions |
| 22 | 9 | 13 | Separate analyses cover codimensions 11 through 13. The range zero through ten remains incomplete |
| 23 through 30 | 8 down to 1 | 15 up to 29 | The general counts apply. No complete exclusion is claimed |
| 31 | 0 | Not applicable | There is no generic kernel vector to differentiate |

The longer calculations involve additional restricted multiplication bounds and local structure results. In particular the reported work at 20 and 21 uses a cost of **25** on an arbitrary eight-dimensional input space. Replacing it by a bound of 24 would require revisiting the affected cases. A list of surviving integer patterns alone cannot certify the corresponding geometric exclusions.

Here is one transferable constraint behind the higher cases. Let $I$ be a subset of vertices and $N[I]$ its closed neighborhood in the active graph. With $L$ product corrections as in §2, the combined map $Y\mapsto(X_iY)_{i\in I}$ uses at most $|N[I]|+L$ right-side functionals. Its rank is four times the dimension of the sum of the row spaces of the $X_i$. Independence of the $X_i$ gives

$$
|N[I]|+L\ge4\dim\sum_{i\in I}\operatorname{row}X_i
                         \ge4\lceil |I|/4\rceil .
$$

There is also a column version. The same $L$ corrections serve all selected rows and columns. A proof that saves a correction on one restriction need not save it on the complete product.


## 5. Converting a hypothetical weight exclusion into a rank bound

Suppose that **every** span of 47 independent products containing the sixteen target coordinates, at **every** common basis, satisfies $k>K_0$, where $16\le K_0\le31$. Then

$$
R(4,4,4)\ge 2K_0-14 .                      \tag{5}
$$

Indeed a formula of length at most $2K_0-15$ leaves at least $2(31-K_0)$ places after selecting independent products. Fix a common basis of that list. For $31-K_0$ distinct unordered coordinate pairs adjoin both off-diagonal units, skipping those already in the span. Complete to 47 independent products with further matrix units. Each chosen pair now supports a kernel vector

$$
t_i E_{ij}+t_j E_{ji}.
$$

These vectors are independent, giving $k\le K_0$. This proves (5). The proof requires that added products with zero output coefficients be permitted.

For example, exclusions through $K_0=21,27,28,29,30,31$ would yield respectively $28,40,42,44,46,48$ by this argument. At $K_0=30$ a length-46 formula has only one spare place. Its unpadded skew map may already be injective on $d=30$ dimensions. Every additional product outside its span would have to raise the weight. Excluding all *padded* weights through 30 does not by this reasoning exclude that possibility.

The [finite check](verify_routes_weights.py) demonstrates this obstruction for general rank-one lists without a multiplication requirement. It takes the diagonal units and thirty fixed integer rank-one products. At three specified weights the three matrices of skew columns each have rank 30. Seek an arbitrary off-diagonal matrix $P$ whose skew evaluations lie in all three respective images. There are 240 unknown coordinates of $P$ and three sets of thirty combination coefficients. The resulting $360\times330$ integer matrix has rank 300 modulo 1009. Its rational rank is at least 300. The original thirty products give thirty independent solutions, proving equality. Thus adjoining **any** rational matrix outside the original span raises the generic weight to 31, since otherwise each of the three specialized systems would have a solution. This example is about one common basis and imposes no true multiplication identities.

There is a separate obstruction to deducing a universal increase by change of basis. In the ordinary 64-product coordinate formula, any pair of slots splits by the shared matrix index into four blocks of four coordinates on each side. Every common basis chooses one perfect matching in each block. For each block the remaining products are exactly both directions of each of six unordered pairs. Thus the weight is always $4\cdot6=24$. This example is outside the length-47 range. It shows why a general increase theorem would need further hypotheses.

## 6. Comparing all common bases in one exterior space

Let $A,B$ denote the two sixteen-dimensional spaces of forms and choose independent generic dual vectors $p,q$. Work over their rational function field. Put

$$
F=\ker(p,q)\subset A\oplus B,\qquad
       z_i=\left(\frac{a_i}{p^ta_i},-\frac{b_i}{q^tb_i}\right).
$$

Embed $E$ in $\bigwedge^2(A\oplus B)$ by $a b^t\mapsto a\wedge b$. Contraction by $(p,q)$ takes $M$ to $(-Mq,M^tp)$. Let $g$ be its rank on $E$ and write

$$
N=\{M\in E:Mq=0,\ M^tp=0\}\subset\bigwedge^2 F .
$$

For a common basis $H$ let $L_H$ be the span of its sixteen $z_i$'s. Let $W_H$ be the projection of $N$ in $\bigwedge^2(F/L_H)$. Then the exact weight at $H$ is

$$
k_H=g-16+\dim W_H .                     \tag{6}
$$


To prove it, first take the quotient of $A\oplus B$ by $L_H$. In common basis coordinates it identifies the second basis with the first scaled by the sixteen ratios $(q^tb_i)/(p^ta_i)$. These are algebraically independent since the two bases are independently invertible changes of coordinates on the generic dual vectors. The exterior image of $E$ therefore has dimension $k_H$. Contraction on this quotient has image of dimension $g-16$, as the contractions of the basis products span exactly $L_H$. If a projected bivector now contracts to zero, subtract a combination of those basis products to kill its original contraction. Such a subtraction does not change the projected bivector. This identifies the remaining kernel with $W_H$.

For fifteen common labels $C$ admitting a completion, define $L_C,W_C$ in the same way and put $V=F/L_C$. If $v_j$ is the image of $z_j$ for a completing label, then

$$
k_{C\cup\{j\}}=g-16+\dim W_C-
                     \dim\{\omega\in W_C:v_j\wedge\omega=0\}.      \tag{7}
$$

Indeed the kernel of exterior projection off $v_j$ is $v_j\wedge V$. For several replacements with projected span $U$, the lost dimension is $\dim(W_C\cap(U\wedge V))$. Thus an exchange can be tested without assigning unrelated weights to the different bases. This identity supplies no guarantee that a basis with smaller weight exists. At $k=d$ the generic skew kernel is zero, and a special weight with a nonzero kernel cannot substitute for a generic vector in (2).


## 7. Signed determinants across the weights

Let $a_i,b_i,c_i$ be nonzero rational forms on the three matrix slots, with coefficient columns denoted by the same letters. Set

$$
M(X)=\sum_{i=1}^n a_i(X)b_ic_i^t,\qquad
 F_D(X)=[z_D]\det\left(M(X)+\sum_i z_i b_i c_i^t\right),
 \qquad z_D=\prod_{i\in D}z_i .
$$

The trilinear form is $Y^t M(X)Z$ in vector coordinates. For each sixteen-set $J$ define its signed weight

$$
w_J(X)=\det[b_i]_{i\in J}\det[c_i]_{i\in J}
                            \prod_{i\in J}a_i(X),
$$

using the same order in both determinants. This scalar weight is a different object from the rank $k$.

For a true multiplication formula at a rank-one $X$, the matrix $M(X)$ has rank four. Fewer than twelve rank-one updates leave it singular. Cauchy–Binet therefore gives

$$
\sum_{J\supset D}w_J(X)=F_D(X)\prod_{i\in D}a_i(X)=0
                                  \qquad (|D|<12).                 \tag{8}
$$

Choose a rational rank-one $X$ where every first read is nonzero. Such points exist since the rank-one family spans and the product of its nonzero evaluation polynomials is nonzero. Inside a common basis choose an inclusion-minimal $D$ whose containing sum is a nonzero number $\lambda$. The full basis has nonzero weight, so the choice exists, and $|D|\ge12$. Inclusion-exclusion gives, for every $T\subset D$,

$$
\sum_{J\cap D=T}w_J(X)=(-1)^{|D|-|T|}\lambda .
$$

There are at least 4096 common bases, with at least 2048 weights of each sign. A second version divides by a weight of minimum 2-adic valuation before reducing modulo two. Choose a minimal $D$ anew inside a basis attaining that minimum. Every intersection class then contains an odd number of bases attaining the minimum. No reduction of the original algorithm modulo two is required.

### An exact converse using short cycles

The following criterion uses the full polynomial identities. Define the order of a polynomial $P$ to be the lowest exponent of $\tau$ in $P(uv^t+\tau H)$, with independent $u,v,H$, and give zero infinite order. Write

$$
D_0(X)=\det M(X),\qquad
          N_{ij}(X)=c_i^t\operatorname{adj}(M(X))b_j .
$$

Put an edge $i\to j$ when $N_{ij}$ is not identically zero. Loops are allowed.

A rational formula with at most 47 products exists if and only if for some $n\le47$ there are lists as above satisfying the following conditions.

1. $D_0\ne0$ as a polynomial and $\operatorname{ord}D_0\ge12$. The slice at $Y=I_4$ is invertible.
2. The directed graph is strongly connected.
3. Through each edge select one shortest simple directed cycle. For its vertex set $D$, if $s=|D|<12$, require $\operatorname{ord} F_D\ge12-s$.

The graph can be checked before selecting the cycles. Including the determinant, there are at most $1+47^2=2210$ order conditions. An order condition here is an identity in all the indicated variables.

**Necessity.** A true formula has the two invertible slices. At $X=uv^t+\tau H$ any determinant term contributing to the coefficient for $s$ updates must take at least $12-s$ further columns from $\tau M(H)$, giving the order bounds. The same bounds follow from (8) at all rank-one inputs by multiaffinity in the updates.

Write $b_j(Y)=\operatorname{tr}(B_jY)$ and $c_i(Z)=\operatorname{tr}(C_i Z)$. At invertible $X$, solving $M(X)Z=b_j$ gives $ZX=B_j$. Hence the graph has edge $i\to j$ exactly when $C_i B_j\ne0$, since the invertible matrices span the full matrix space. If strong connectivity fails, take a nonempty proper set of labels $I$ with no outgoing edges and let $U=\sum_{j\notin I}\operatorname{im} B_j$. It is nonzero and proper, as all $C_i$ for $i\in I$ kill $U$. In the product $YZ$, terms outside $I$ read $Y$ only on $U$, while terms in $I$ vanish when $Z$ has image in $U$. Restricting the inner index to $U$ and to a complement gives two rectangular products computed on disjoint sets of terms. For dimensions one and three the lower bounds sum to $16+32$, by the [inner-three bound](../proof/pencil/rectangle32.md). For two and two the sum is at least $26+26$, by the [rectangular input](../proof/rectangles/sources.md). Both exceed 47.

**Recovering the adjugate orders.** For a nonzero homogeneous polynomial of degree $d$ and order $h$, substituting a linear combination of four rank-one matrices gives individual degrees at most $d-h$. Fix one summand and scale the other three by $\tau$ to see this. Sums of four rank-one matrices fill the matrix space, so $d\le4(d-h)$. Thus $D_0$ has order exactly twelve and every nonzero $N_{ij}$ has order at most eleven. For the selected vertex sets the determinant lemma gives

$$
\det N[D,D]=D_0^{s-1} F_D,\qquad
                   \operatorname{ord}\det N[D,D]\ge11s .
$$

For $s\ge12$ the latter inequality holds without a test.

If an edge has order below eleven, choose one with shortest return cycle among such edges. Number its selected cycle $1\to2\to\cdots\to s\to1$, with the chosen edge last. The cycle product has order below $11s$. Any permutation consisting of shorter cycles has either zero product or order $11s$. Another Hamiltonian cycle cannot occur. A forward jump $i\to j$ with $j>i+1$ would shorten the cycle containing the last edge, and without such a jump the route starting at 1 is forced. The single-loop case is immediate. The determinant inequality is contradicted. Therefore every adjugate entry has order at least eleven, because both lists $b_i,c_i$ span by invertibility.

**Recovering multiplication.** Choose a rational invertible $X_0$ with $M(X_0)$ invertible, and replace the map by $M(X_0)^{-1}M(X_0X)$. This preserves the orders and gives $M(I)=I$. For the four diagonal units $P_i$ in any rationally conjugated matrix basis, the individual degree bounds imply

$$
\det M\left(\sum x_iP_i\right)=\prod x_i^4,\qquad
    M\left(\sum x_iP_i\right)^{-1}=\sum_i L_i/x_i.
$$

Indeed the only possible exponents in a degree-fifteen adjugate entry are permutations of $(3,4,4,4)$. Differentiating at all $x_i=1$ gives $L_i=M(P_i)$. Comparing quadratic coefficients in $M(I+tX)^{-1}$ gives $M(X^2)=M(X)^2$ for diagonal matrices in each such basis, hence everywhere by density. The linear term of the determinant also gives $\operatorname{tr} M(X)=4\operatorname{tr} X$.

For completeness, the matrix-unit proof of the Jordan homomorphism decomposition is short. The four $M(E_{ii})$ are pairwise orthogonal idempotents of rank four summing to the identity, by polarization, trace and $PQ+QP=0$ for distinct such idempotents. Write $U_i$ for their images. Polarization with these idempotents leaves only two blocks of $M(E_{ij})$ for $i\ne j$, namely $F_{ij}:U_j\to U_i$ and $G_{ij}:U_i\to U_j$. Polarizing with other units gives

$$
F_{ij}F_{jk}=F_{ik},\qquad G_{jk}G_{ij}=G_{ik},\qquad
   F_{ij}F_{ji}+G_{ji}G_{ij}=I_{U_i},
$$

where the first two equations use three distinct indices. Inserting a third index shows that $F_{ij}F_{ji}$ is independent of $j$ and acts identically on the images of $F_{ik}$. It is a projection and $G_{ji}G_{ij}$ is its complementary projection. The same identities show that the $F$'s identify the first summands in all $U_i$ and vanish on the second, with the $G$'s doing the reverse. Choosing compatible bases gives $p$ copies of $X$ and $q$ copies of $X^t$, $p+q=4$, all over the rationals.

If both types occur, any fixed left vector reads at most $p$ row combinations of $X$ and $q$ column combinations. Choose a nonzero column annihilated by the $p$ row forms and a nonzero row annihilating the $q$ column directions. Their outer product lies in the kernel of this slice. This contradicts the invertible second slice, whose existence is invariant under the changes of coordinates. Four copies of one type give ordinary multiplication after regrouping columns, transposing the first input when needed, and identifying the output by the trace pairing. All operations preserve the length.

This converse uses the actual coefficients of the signed determinants. The sign and parity counts alone do not establish their identities. Likewise the count of 2210 families measures the number of polynomial tests and gives no bound on the cost of solving for unknown lists.


## Reproducing the finite checks

Run the following in the directory of this appendix with Python 3.8 or later.

`python -B verify_routes_weights.py`

The script enumerates the integer relaxation of (4), obtaining zero patterns at weights 16 and 17 and ten at weight 18. It checks the rank certificate in §5, then the counts of eleven-subsets and cycle tests in §7. It requires only the Python standard library. Its scope excludes the separate higher case calculations and the proof of the polynomial identities.

## Mathematical context

The derivative in §2 is the usual tangent condition for a matrix of maximal rank in a family. See [Draisma, Lemma 14](https://arxiv.org/pdf/math/0407240). For the connected tensor estimate compare [Lovitz and Petrov, Theorem 4](https://arxiv.org/pdf/2103.15633) and [Mirandola and Zémor, Theorem 3.3](https://arxiv.org/pdf/1501.06419). The triangle relations in §3 have the same algebraic form as the [cycle equations of Pistone and Rogantin](https://arxiv.org/pdf/1007.4282). The matrix-unit decomposition in §7 is the split matrix case of the classical Jordan homomorphism decomposition of Jacobson and Rickart. The elementary arguments above are included to specify exactly which versions are needed.

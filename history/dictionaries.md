# What the same list of products can recover

Let $M=\operatorname{Mat}_4(\mathbb Q)$. A dictionary consists of products $a_i(X)b_i(Y)$ of rational linear forms. Its measurement map $D$ sends $X\otimes Y$ to this list of values. Write $\mu(X\otimes Y)=XY$. The dictionary works exactly when $\mu$ factors linearly through $D$. The following tests and examples concern exact multiplication. None decides whether a successful list of length 47 exists.

## 1. One fixed scalar output suffices

Set $\beta=2^{1/16}$ and $K=\mathbb Q(\beta)$. Number the rows and columns from zero. The following bilinear form has rank four over $K$.

$$
f(X,Y)=\sum_{j=0}^3
 \left(\sum_{i=0}^3\beta^i X_{ij}\right)
 \left(\sum_{k=0}^3\beta^{4k}Y_{jk}\right).
$$

For **every** rational dictionary, membership of $f$ in the $K$-span of its products is equivalent to recovery of $XY$ over $\mathbb Q$. Indeed $f=\sum_{i,k}\beta^{i+4k}(XY)_{ik}$. Eisenstein's criterion gives a rational basis $1,\beta,\ldots,\beta^{15}$. Expanding each output weight in this basis recovers the sixteen rational weights, and the converse follows by packing the weights in the same order. The four nonzero rank-one blocks indexed by $j$ have disjoint left and right coordinates. The input forms must remain rational.

There is a useful sharpness check. The rational 48-term example obtained by restoring the missing scalar term to the product modulo scalars in [Route 7](recovery.md) has three independent lists of 48 paired products. The counts of ordinary matrix ranks $1,2,3,4$ in its three factors are respectively $(32,8,8,0)$, $(32,16,0,0)$ and $(32,0,8,8)$. These are finite observations on that example, checked by rational elimination and the 4096 scalar identities. The example coefficients are not included here. The sharpness argument in this paragraph uses those observations. A scalar contraction with rationally dependent coefficients kills some nonzero rational output matrix $L$. By cyclic permutation in the trace formulation, choose an output term of rank $\operatorname{rank}L$. Invertible changes of the two outer bases can send that output to $L$, since they act by independent left and right multiplication. Deleting its product preserves the contraction but loses a required output by independence. Thus a universal test of this particular form needs degree at least sixteen even on lists of exactly 47 products.

## 2. Reaching length 47 with all three pairings independent

A rational formula of length at most 47 exists if and only if one exists with exactly 47 nonzero terms for which each of

$$
(a_i\otimes b_i)_i,\qquad(a_i\otimes c_i)_i,\qquad(b_i\otimes c_i)_i
$$

is independent. Here $c_i$ is the third linear form in the trace convention. Take a shortest formula. Any dependence in one list would eliminate a term by changing the remaining factors in the third slot.

Suppose the current length is $r<47$ and all three lists are independent. Contracting a slot with the identity gives a nonsingular pairing. Cauchy–Binet therefore gives a set $I$ of sixteen labels forming bases in slots $a,b$, and a possibly different set $J$ forming bases in slots $a,c$. On the same array $I\times J$, each of

$$
a_j\otimes b_i,\qquad a_i\otimes c_j,\qquad b_i\otimes c_j
$$

runs through a basis of a 256-dimensional space. At most $3r<256$ cells fail at least one requirement that the displayed vector lie outside its old pair span. Choose a surviving cell. In particular $i\ne j$.

Replace the factors of term $j$ by $t a_j,t^2 b_j,t^{-3}c_j$. In each pairing the mixed coefficient of

$$
F(s)=(a_i+st a_j)\otimes(b_i+st^2 b_j)\otimes(c_i+st^{-3}c_j)
$$

means the coefficient of $s$ in the corresponding two factors. Modulo the old pair span it is a sum of two distinct powers of $t$ times vectors, at least one nonzero. A zero mixed coefficient in the quotient rules out that parameter. Each pairing forbids at most one positive $t$. Choose a common admissible value among $1,2,3,4$. The sum of the two original terms is

$$
-2F(1)+\tfrac13F(2)+\tfrac83F(1/2).
$$

In each pairing the three evaluations span the two original pairs and the new mixed coefficient by quadratic interpolation. The dimension therefore increases by one in all three lists. Iteration proves the claim. It permits changing the formula and makes no assertion of minimality at length 47.

## 3. A positive matrix and a rational splitting test

Let $S$ be the space of the sixteen output forms of $XY$. Choose 31 rank-one products independent modulo $S$, with span $A$, and put $E=S\oplus A$. Write $\rho:E\to S$ for projection and $E_y:E\to M^*$ for evaluation in the second input at $y$. Use rational bases.

An equivalent existence test for the rational problem asks for some such choice of anchors and a rational symmetric $47\times47$ matrix $G$ satisfying

$$
\begin{aligned}
 &G\succeq0,\qquad\operatorname{rank}G=16,\qquad
    \rho G\rho^t\succ0,\qquad B=E_I G E_I^t\succ0,\\
 &E_y G E_z^t=E_z G E_y^t\quad(y,z\in M).
\end{aligned}
$$

There is one arithmetic condition. Put $L=G E_I^tB^{-1}$, $M_y=E_yL$. Require that the characteristic polynomial of each $M_y$ for $y$ a matrix unit split over $\mathbb Q$. Over $\mathbb R$ the analogous test omits splitting.

For necessity, extend a basis of the successful products to 47 independent products by adjoining coordinate products as needed. Write the resulting formula as $\sum_i a_i(X)b_i(Y)C_i$. At $Y=I$ the map is the identity, so Cauchy–Binet selects sixteen labels with $a_i$ and $C_i$ each forming a basis and $b_i(I)\ne0$. The complementary labels are anchors, since projection of $S$ onto the selected coordinates is invertible. For the sixteen selected products $v_i$ in $E$ take $G=\sum_i v_i v_i^t$. Both $\rho v_i$ and $E_Iv_i$ form bases. The symmetry equations follow from rank one, and $M_y$ is diagonal in the latter basis with eigenvalues $b_i(y)/b_i(I)$.

Conversely $E_I L=I_{16}$. Since the columns of $G E_I^t$ span the image of $G$, we have $G=LBL^t$ and $\rho L$ is invertible. The symmetry equations first give $M_yB=BM_y^t$ and then $M_yM_z=M_zM_y$. These commuting operators are self-adjoint for $B^{-1}$. Splitting gives a common rational eigenbasis $a_i$ by solving linear equations within successive eigenspaces. Then $E_y L a_i=b_i(y)a_i$ for linear $b_i$ with $b_i(I)=1$. Thus $L a_i$ are rank-one products with independent projections to $S$, proving recovery.

One splitting check suffices. First find $h$ for which all $M_y$ on matrix units belong to $\langle I,M_h,\ldots,M_h^{15}\rangle$. Try

$$
h=(1,t,t^2,t^3)^t(1,t^4,t^8,t^{12}),\qquad t=0,1,\ldots,1800 .
$$

In a common real eigenbasis, differences of distinct eigenvalue functions on this curve are nonzero polynomials of degree at most fifteen. At most $15\binom{16}{2}$ parameters are forbidden. Interpolation gives the required span, and the linear equations for membership have rational coefficients. At the first successful $h$, check rational splitting of $M_h$. This works even with repeated eigenvalues. For **fixed** anchors the test also requires invertibility of the evaluation of the sixteen supplements at $I$. The Cauchy–Binet argument allows reselecting the anchors.

## 4. Six independent obstructions to rational recovery

Arrange the coordinates in outer and inner order, transposing the right input, so $S=\{X\otimes I_4\}$. In six distinct outer cells assign the respective primes $p=5,13,17,29,37,41$. In each cell put $\epsilon=(1-p)/4$ and

$$
F=\begin{pmatrix}0&0&1\\1&0&0\\0&\epsilon&0\end{pmatrix}\oplus(1),
 \qquad u=(1,1,1,0)^t .
$$

Use the five rank-one anchors $F^{-1}E_{jj}$ for $1\le j\le4$ and $F^{-1}uu^t$, each supported only in this cell. Put one matrix unit in a seventh cell. These 31 anchors are independent modulo $S$. Indeed after multiplication by $F$, the five generators are independent and have constant off-diagonal entries in the leading three-square block, whereas $F$ does not.

Over any characteristic-zero extension $K$, the projections of rank-one points in $S+A$ span exactly the outer matrix units for which $\sqrt p\in K$. To see this, normalize a nonzero output coordinate to one. The corresponding block after left multiplication by $F$ has the form $F+\operatorname{diag}(d_1,\ldots,d_4)+tuu^t$. Its two cyclic products of off-diagonal entries must agree, giving

$$
t^3=(t+1)^2(t+\epsilon),\qquad
 (2+\epsilon)t^2+(1+2\epsilon)t+\epsilon=0 .
$$

The discriminant is $p$. At a root all six off-diagonal entries are nonzero. They lie on a six-cycle in the bipartite graph of rows and columns. Factoring along five edges determines the row and column factors up to scale, and the equation gives the last edge. Choose the diagonal entries accordingly, cancel the fourth diagonal entry and set all other blocks to zero. This realizes the specified rational output direction by a product over the extension field. At every other outer cell a nonzero multiple of $I_4$ cannot be reduced to rank one by a single matrix unit. Thus the recoverable dimension is zero over $\mathbb Q$ and six over $\mathbb R$. Rationality of the output direction alone is insufficient.

## 5. A witness to failure

For a fixed dictionary, failure is equivalent to a rational tensor in $\ker D$ with nonzero product under $\mu$. Indeed this is exactly the obstruction to factoring $\mu$ through the measurement image, since maps on a subspace extend linearly. The following shorter witness is a further result reported in the historical work. Its longer proof is omitted.

For an arbitrary failed list of at most 47 rational products, there are at most six rational input pairs with

$$
\sum_j D(X_j\otimes Y_j)=0,\qquad
       \sum_j X_jY_j\ne0.
$$

The converse follows by applying any proposed decoder. The bound allows repeated measurements and nonzero input pairs on which all the measurements vanish.

For fixed anchors put $H=\operatorname{span}_{\mathbb Q}\{v\in S+A:\operatorname{rank}v=1\}$. If recovery fails, $A\subseteq H$ and $\dim H\le46$. Apply the result to a rank-one basis of $H$. Subject to the reported bound, a **single** witness then annihilates every available rational product in $S+A$, including those outside the basis. This argument presupposes access to the rational span and a failure of recovery.

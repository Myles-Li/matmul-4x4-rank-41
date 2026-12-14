# Exact recovery from incomplete data

A reconstruction test should answer two questions. Can every formula of the proposed length supply the data in the test? Can every successful choice of data be converted back into one formula on all inputs? The distinction matters even when the last step consists entirely of linear equations. A solution of an earlier system may fail to extend to the next one.

Throughout this chapter the field is $\mathbb Q$, $M=\operatorname{Mat}_4(\mathbb Q)$, and success means exact multiplication using at most 47 products of linear forms. Zero terms are allowed. Identify a scalar bilinear form with its $16\times16$ coefficient matrix. Write $S$ for the sixteen-dimensional space spanned by the entries of $XY$ and $\mathcal R$ for the cone of matrices of rank at most one. The dimension of $S$ follows on putting $X=I$. Unless specified otherwise, a span of rank-one points uses **rational** points.

## 1. A dictionary and two ways of leaving terms unspecified

Given products with span $D$, the precise condition for recovering all outputs is $S\subseteq D$. Expressing a basis of $S$ in the list gives the output coefficients. Equivalently, a space $W\supseteq S$ of dimension at most 47 gives a formula if it satisfies

$$
W=\operatorname{span}(\mathcal R\cap W).
$$

Indeed a basis can be selected from the generators. Conversely the span of any successful list is such a $W$. A shorter independent list can be extended to length 47 by adjoining coordinate products outside its span and setting their output weights to zero.

**Thirty-one anchors.** In the padded space choose 31 generators independent modulo $S$. Their span $A$ satisfies $A\cap S=0$ and $W=A\oplus S$. For a proposed $A$, project all the rational rank-one points of $A+S$ onto $S$ along $A$. Success is equivalent to finding such an $A$ for which the image spans $S$. Choose sixteen independent images and lift them using the very same points. Together with the anchors these give a basis of $W$. Infinitely many points can have images in one proper subspace. Counting points alone loses the decisive condition.

**Thirty anchors.** Keep only 30 of these independent generators modulo $S$, put $W=S+A$, and let $L=\operatorname{span}(\mathcal R\cap W)$. Now $\dim W=46$. If $L=W$, the test has already succeeded. Otherwise set $d=\dim(W/L)$. A second exact criterion is that for some choice of these 30 products there exist rank-two matrices $M_1,\ldots,M_d\in W$ forming a basis modulo $L$ with the following property.

Let $U$ and $V$ be the intersections of their column and row spaces, respectively, viewing rows as columns after transposition. Both must be nonzero. Write $M_j=A_jB_j^t$ with both factors of column rank two. For $u\in U,v\in V$ write $u=A_j x_j,\ v=B_j y_j$. Each bilinear form $\beta_j(u,v)=y_j^t x_j$ on $U\times V$ must be nonzero as a form. It is independent of the factorization, since a basis change on the two columns acts on the other factor by the inverse transpose.

To see necessity let $P=uv^t$ be the discarded generator. In $W+\langle P\rangle$ each generator outside $W$ can be rescaled to $P+M$ for some $M\in W$ of rank at most two. The differences together with $L$ span $W$. A difference contributing to a basis modulo $L$ has rank two, so its row and column spaces contain the directions of $P$. The identity

$$
M_j+tuv^t=A_j(I_2+t x_j y_j^t)B_j^t,\qquad
        \det(I_2+t x_j y_j^t)=1+t\beta_j(u,v)
$$

gives $\beta_j(u,v)=-1$ for the normalized differences. Conversely choose a **single** rational pair $u,v$ avoiding the zeros of all the $\beta_j$. Such a pair exists because the product polynomial is nonzero over an infinite field. Each $M_j-uv^t/\beta_j(u,v)$ has rank one. These $d$ matrices, $uv^t$, and a rank-one basis of $L$ span a space containing $W$, using at most 47 products. Nonzero intersections alone would not suffice. The matrix exchanging the first two coordinates and killing the rest, and $\operatorname{diag}(1,0,1,0)$, have both common directions equal to $e_1$, but the first form vanishes on them.

## 2. Hiding eleven terms by restricting one input

Here the sixteen-space is written in another orientation as $S'=\{G(X):X\in M\}$, where $G(X)$ is the linear operator $Y\mapsto XY$. A right read and an output together give a rank-one matrix $cb^t$.

It suffices, and is necessary, to find a five-dimensional rational subspace $L\subset M$ containing $I$, and at most 36 products computing $XY$ for $X\in L$ and arbitrary $Y$, such that the span $F$ of their matrices $cb^t$ satisfies

$$
F+S'=\operatorname{span}\bigl(\mathcal R\cap(F+S')\bigr).
$$

Right reads and outputs of terms vanishing on $L$ may be retained. Since $G(L)\subseteq F\cap S'$, the sum has dimension at most $36+16-5=47$. A rank-one basis recovers the unrestricted left coefficients.

For the converse choose a basis among the left forms of a full formula. Write $D_1,\ldots,D_{16}$ for the dual input matrices. Some monomial with nonzero coefficient in $\det(\sum t_i D_i)$ involves at most four variables. The corresponding matrices therefore span a space containing an invertible rational $X_0$. Enlarge the selection to five basis matrices. The other eleven basis forms all vanish on their span. Replace $X$ by $X_0X$ and multiply the output on the left by $X_0^{-1}$, so that the new five-space contains $I$. Retain all terms except the eleven selected for removal. Modulo their retained span $F$, the full operator $G(X)$ is a combination of the eleven omitted matrices with independent coefficient forms. Evaluating on dual inputs recovers each omitted matrix modulo $F$. Thus $F+S'$ coincides with the original rank-one generated span in the new coordinates.

The purely linear variant only asks for at most 36 generators whose span meets the target in dimension at least five, together with the same generation condition. This is the version checked in the accompanying Lean theorem on hidden products.

## 3. Lifting an eight-by-nine projection

Let $S_o$ be the sixteen target coefficient matrices. Fix rational matrices $L,H$ of sizes $16\times8$ and $16\times9$, both of full column rank, such that $T_o=L^t S_o H$ are independent. Such a choice exists. The matrices $X$ supported on the first column and $Y$ supported on the first row already give sixteen independent output forms by restriction. Enlarge those two input spaces to dimensions eight and nine.

Select 31 rank-one matrices which, together with the $T_o$, form a basis of a 47-dimensional space $W$. The following is an exact existence test.

* Choose at most 47 pairs $x_i,y_i$ with $x_iy_i^t\in W$. Repetitions and zero projections are permitted. Keep both factors even if the product is zero.
* Solve $T_o=\sum_i c_{oi}x_iy_i^t$ simultaneously for the outputs.
* Find full left vectors $a_i$ satisfying $L^ta_i=x_i$ and $S_o H=\sum_i c_{oi}a_i y_i^t$.
* Find full right vectors $b_i$ satisfying $H^tb_i=y_i$ and $S_o=\sum_i c_{oi}a_i b_i^t$.

The final equations give multiplication directly. In the other direction project an existing formula. Its projected span already contains the sixteen targets. Adjoin coordinate products to reach dimension 47, then extract a basis modulo the targets from these generators. The extra generators need not be used as terms of the formula. This handles all rank drops under the fixed projection. The initial number of projective parameters drops from $31(15+15)=930$ to $31(7+8)=465$. These numbers count only the seed data. All choices left by nonunique linear systems must still be allowed.

A useful rejection test is obtained by writing coordinates $z$ in any basis of a proposed $W$, of dimension $r$. Let $E_j z$ denote column $j$. Replace each $z_i z_k$ in the two-by-two minors by the corresponding entry of a symmetric matrix. Write $K$ for the resulting linear kernel. Define

$$
U=\{(Z_1,\ldots,Z_9)\in K^9:E_j Z_k=E_k Z_j\text{ for all }j,k\}.
$$

For a nonzero rank-one point $xy^t$ with coordinates $z$, the tuple $Z_j=y_jzz^t$ lies in $U$. Independent points yield independent tuples, as one sees by taking a common linear combination of the components that is nonzero on each $y$ and changing coordinates to include the points as basis vectors. Thus $\dim U<r$ precludes generation. If $\dim U=r$ and generation holds, there are exactly $r$ projective rank-one points. In the basis they provide, every component of every tuple is diagonal. The square of a further direction would have an off-diagonal entry.

## 4. Eight tests for a common correction

This is a different use of projections. Order coordinates by the two inner indices $k,l=0,1,2,3$, with the external pair of indices inside each $4\times4$ block. A correction from $S$ adds the same matrix $X$ to all four diagonal blocks and leaves the others fixed. Take a linear combination $N$ of the 31 anchors from section 1, with blocks $N_{kl}$. Assume for the moment that every off-diagonal block is nonzero.

For each two-element set of block rows take the complementary block columns and require the resulting eight-by-eight matrix to have rank at most one. Omit the test on rows $\{2,3\}$. The other five tests force

$$
N_{kl}=u_kv_l^t\quad(k\ne l).
$$

Indeed the bipartite graph on the four row and four column vertices with the matching deleted is the edge graph of a cube. The six tests correspond to its faces. Each tested face identifies the directions at both ends of its edges. Every vertex retains at least two incident faces, enough to identify the directions on all three edges. After choosing representatives, the nonzero scalar edge factors have equal products on opposite pairs of edges of every tested face. Multiplying the consistently oriented face ratios cancels each edge with its reverse. The omitted face also has ratio one. Every cycle is generated by the face boundaries, so the edge factors split into rational vertex factors by propagation along a spanning tree. Absorb them into $u_k,v_l$.

Connectedness leaves only a common reciprocal rescaling. The four diagonal products $C_i=u_i v_i^t$ are fixed. For example, if $N_{12}[r,t]\ne0$, then

$$
C_0[a,b]=\frac{N_{02}[a,t]N_{10}[r,b]}{N_{12}[r,t]}.
$$

For $i=1,2,3$, let $k<l$ be the other two indices distinct from $0,i$. The last three tests impose rank at most one on

$$
\begin{pmatrix}
 N_{00}+N_{0i}-N_{i0}-N_{ii}&N_{0k}-N_{ik}\\
 N_{l0}+N_{li}&N_{lk}
 \end{pmatrix}.
$$

Each test kills a common diagonal correction. In a rank-one completion the bottom right block is nonzero, so the two off-diagonal blocks determine the top left block uniquely by the two-by-two minors. Comparison with the matrix having blocks $u_kv_l^t$ gives $C_i-N_{ii}=C_0-N_{00}$ for all $i$. Thus one common correction $X=C_0-N_{00}$ works. Necessity of the eight tests follows by projecting a rank-one completion.

For the existential problem the nonvanishing assumption costs nothing. A common change of inner basis acts on the block arrays by conjugation on their inner indices and preserves $S$. For any one nonzero rank-one product, the condition that a specified block row factor or block column factor be nonzero holds on a nonempty open set of basis changes. A nonzero vector or covector can have a nonzero component in any specified position after a basis change. Clear determinants and avoid finitely many zero polynomials over the rationals, simultaneously for the sixteen completing products. Their off-diagonal blocks agree with those of the corresponding $N$'s. Consequently existence is equivalent to finding anchors for which the corrections obtained in this way span all $4\times4$ matrices. Failure of the nonvanishing condition in one fixed basis cannot by itself reject a particular dictionary.

## 5. Twenty-five left inputs determine a change of coordinates

Let $e_1,\ldots,e_4$ be standard and $e_5=\sum_{i=1}^4 e_i$. For a rational bilinear map $F$ put $M_{ij}(Y)=F(e_ie_j^t,Y)$. Then $F(X,Y)=H(XG(Y))$ with invertible rational linear maps $G,H$ precisely under these three conditions.

* All 25 operators $M_{ij}$ have rank at most four.
* For each $j\le5$ the images with $i=1,\ldots,4$ span the sixteen-dimensional output.
* The sixteen operators with $i,j\le4$ have zero common kernel.

Fix $j$. The first four images have dimension four each and form a direct sum. Thus $M_{5j}$ has the same kernel as the stack $D_j=(M_{1j},\ldots,M_{4j})^t$ of four maps into four copies of the output space. In particular $D_j$ has rank four. The row spaces of $D_1,\ldots,D_4$ are independent by the common-kernel condition. Consequently the image of $\sum_{j=1}^4 D_j$ is the sum of the four images. Indeed one can prescribe the four inputs modulo their individual kernels independently. Since this sum equals $D_5$ of rank four, all four images coincide.

Choose a rational basis matrix $U$ for this common image, with four row blocks $U_i$, and write $D_j=U V_j$. Thus $M_{ij}=U_i V_j$. Stacking the $V_j$ gives an invertible input transformation by the common-kernel condition. Concatenating the $U_i$ gives an invertible output transformation by the spanning condition. These are $G,H$ in row coordinates. Conversely ordinary multiplication satisfies the three conditions, and both transformations preserve them. Recover $XY=H^{-1}F(X,G^{-1}Y)$ at the same length.

The last rank check can be essential. Take $F(X,Y)=(D\circ X)Y$, where $\circ$ means entrywise multiplication and all entries of $D$ equal one except $D_{11}=2$. The image and kernel conditions hold. Every prescribed left slice except $(5,5)$ acts by a rank-one left matrix and hence has rank four. At $(5,5)$ it acts by $D$ of rank two and has rank eight.

## 6. Four compatible columns and a determinant

Allow zero terms to reach 47 labels. Write $a_{ij}\in\mathbb Q^{47}$ for the left reads on $E_{ij}$. Choose a full row rank $16\times47$ matrix $P$. Its kernel has dimension 31. A prospective right column consists of four vectors $b_k\in\mathbb Q^{47}$. Impose

$$
P(a_{ij}\circ b_k)=\delta_{jk}P(a_{i1}\circ b_1)
                   \qquad(1\le i,j,k\le4).
$$

For fixed $a,P$ these are linear equations. Write $E$ for their solution space and $D(b)$ for the matrix with columns $P(a_{i1}\circ b_1)$. The test asks for four solutions $b^{(l)}$ for which

$$
H=[D(b^{(1)})\mid D(b^{(2)})\mid D(b^{(3)})\mid D(b^{(4)})]
$$

is invertible. Any formula supplies $P$ by taking its output matrix in column order. The identities on matrix units give $H=I$. Conversely the output map $H^{-1}P$ gives all matrix-unit products, hence all products by bilinearity. This is the criterion formalized in the accompanying file on zero products. In that file the determinant condition itself forces full row rank of $P$.

For fixed left reads and kernel, the choice of $P$ up to a basis change is immaterial. Choose a basis of $D(E)$ and one preimage of each basis element. In its coordinates, $\det H$ is homogeneous of degree four separately in four lists of variables. One may test the polynomial identity exactly. Alternatively each list of $d=\dim D(E)>0$ coordinates can be restricted to nonnegative integers of sum four. Eliminate the last coordinate. The products of binomial polynomials indexed by multi-indices of sum at most four have a unit triangular evaluation matrix on that simplex lattice, ordered by total degree. They determine the restriction to the affine hyperplane and homogeneity then determines the whole polynomial. Apply this to each list. This finite test leaves the outer choice of the left reads and kernel unrestricted.

## 7. All test products equal one matrix unit

For a dictionary of $r$ independent products let $v:M\otimes M\to\mathbb Q^r$ be its evaluation map, and let $\mu(X\otimes Y)=XY$. The recoverable output dimension is

$$
r-\dim v(\ker\mu).
$$

Indeed $v$ is onto, and the linear combinations of its components that factor through $\mu$ are exactly the annihilator of $v(\ker\mu)$.

There is a fixed set of 241 input pairs, each matrix of rank two with entries in $\{-1,0,1\}$, all with product $E_{11}$, whose tensor differences span $\ker\mu$. The following construction also gives a way of selecting the list.

Take $u,v_0$ independently in $\{e_2,e_3,e_4,e_1+e_2\}$. For the inner row and column $\alpha,\beta$ take the twelve pairs $e_i^t,e_j$ with $i\ne j$ and the three pairs $e_i^t+e_{i+1}^t,e_i-e_{i+1}$ for $i=1,2,3$. Choose $k$ the smallest inner coordinate unused by that pair. For $s,t=\pm1$, put

$$
X_s=e_1 e_k^t+s u\alpha,\qquad
          Y_t=e_k e_1^t+t\beta v_0^t .
$$

Direct multiplication gives the asserted answer. The two outer factors on either side are independent. The coordinate $k$ lies outside both inner supports, and $\alpha\beta=0$ even when those supports overlap. The signed sum $\frac14\sum_{s,t}st\,X_s\otimes Y_t$ is $(u\alpha)\otimes(\beta v_0^t)$. The signs sum to zero. The four choices on each outer side are bases, and the fifteen inner tensors span the traceless matrices by the off-diagonal units and adjacent diagonal differences. Thus these differences give all $16\cdot15=240$ dimensions of $\ker\mu$. Fix a first pair and take 240 independent differences from it among the 960 pairs.

For $r=47$, a dictionary succeeds exactly when the affine dimension of its values on these 241 pairs is 31. A failed dictionary admits a witness of 33 pairs with 32 independent differences. This smaller witness may depend on the dictionary. For $r=48$, affine dimension 32 is compatible with full recovery. The same value for $r=47$ means exactly fifteen outputs are recoverable.

## 8. What each test leaves to choose

In sections 1 and 2 the unresolved operation is generation over the rationals. Section 3 separates the two lifting stages and exposes a linear obstruction before either lift. Section 4 reconstructs a unique common correction on an open set. Section 5 permits invertible changes of two physical spaces. Section 6 eliminates the last four right columns for fixed initial data. Section 7 is a test of a fixed dictionary with freely chosen output coefficients. Each direction of recovery uses simultaneous compatibility. None of these equivalences supplies a successful dictionary or rules out all dictionaries.

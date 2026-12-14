# A nine-dimensional space with full support in four by three costs at least 27

This proof is over $\mathbb C$. We follow the notation of [the rectangular appendix](../rectangles/rectangle-bounds.md). We use its §§1–3, the eight-dimensional bound in [the row estimates](../pencil/rows.md) §1, and the same rank-26 theorem and tangent method as in [the source catalogue](../rectangles/sources.md).

## 1. The restriction theorem

For $\mathcal B\subset\mathbb C^{4\times3}$ of dimension nine assume the sum of its images is all of $\mathbb C^4$. The common kernel is automatically zero, since a nonzero common kernel would allow at most eight dimensions. Then

$$
c(\mathcal B)=R\big((M,Y)\mapsto MY:
                M\in\mathcal B,\ Y\in\mathbb C^{3\times4}\big)\ge27.
$$


As in the rectangular appendix we may transpose the space by interchanging the other two trilinear slots. Thus work with a nine-space $B\subset\mathbb C^{3\times4}$ with full row support four. Its column support is three by dimension. Write $D=B^\perp$ for its three-dimensional space of normals in the entrywise pairing.

If $\dim hD=3$ for some row $h\in(\mathbb C^3)^*$, project the three rows of $M$ to two by a rank-two matrix whose rows span $\ker h$ under the standard coordinate identification. The projection on $B$ is surjective. A nonzero annihilating form would lift to a nonzero element of $D$ killed by $h$. The kernel of the projection on $B$ is a line, so one can use a first-input correction along this line to eliminate one term. The full two-by-four times four-by-four product still costs 26 by cyclic permutation. This gives the claimed 27.

Assume now $\dim hD\le2$ for every $h$. We first dispose of three possible small supports.

* If $D$ contains $u f^t,u g^t$ with $f,g$ independent, impose $u^tM=0$. In the two remaining rows there is at most one further constraint. This costs at least 24 by the two-by-four hyperplane bound. Four output-test pivots were available in the omitted row by full column support, giving at least 28 in total.
* If $D$ contains $u f^t,v f^t$ with $u,v$ independent, impose $Mf=0$. This leaves at least eight dimensions in three by three, of cost at least 24. Four second-input pivots are available in $f\otimes\mathbb C^4$ by full row support, so the cost is again at least 28.
* If the row support of $D$ has dimension at most two, put it in two columns. The other two columns give a full three-by-two block, of cost at least 20. The eight second-input coordinates on the omitted two columns were independent by full row support and can be used as pivots. This gives at least 28.

In each case the pivots are selected in the original formula on $B$ and eliminated upon imposing the additional restriction.

There is now no nonzero rank-one matrix in $D$. Otherwise write a basis as $u f^t,A,B_1$. Modulo the row line $f^t$, the rows $hA,hB_1$ are dependent for general $h$, hence for all $h$. Two linear maps with pointwise dependent values are proportional or have images in a common line. Indeed for a map of rank at least two compare independent values and their sum, then add each kernel vector to vectors with independent images. For two nonzero rank-one maps use an input at which both are nonzero. Thus either a second independent element of $D$ has rows on $f^t$, or its total row support has dimension at most two. Both cases were excluded.

## 2. The remaining tangent family

For general $h$ we have $\dim hD=2$ by the same pointwise dependence argument. Choose a basis $A_1,A_2,C$ of $D$ with $hC=0$, so the first two values span $E=hD$. The matrix $C$ has rank exactly two. For any row $w$, write

$$
(h+t w)C=\alpha(t)(h+t w)A_1+\beta(t)(h+t w)A_2 .
$$

The coefficients are regular at zero by an invertible minor, and vanish there. To first order, $wC=c_1(w)hA_1+c_2(w)hA_2$, where $c_1,c_2$ are independent linear forms since $C$ has rank two. To second order, modulo $E$,

$$
c_1(w)\overline{wA_1}+c_2(w)\overline{wA_2}=0.
$$

By coprimality, $\overline{wA_1}=c_2(w)u'$ and $\overline{wA_2}=-c_1(w)u'$ for one fixed vector $u'$. Hence $D$ has row support at most three, and thus exactly three.

Put this support in the first three columns. For a general column $x\in\mathbb C^3$, the equations $x^t D y'=0$ in those columns specify one projective $y'\in\mathbb P^2$. The resulting rational map $[x]\mapsto[y']$ has differential of rank two. In fact $D y'$ has dimension two. Its dimension is at most two since it is killed by $x^t$. If it were at most one, two independent matrices in $D$ would kill this fixed $y'$. Their left evaluations at a varying general row are independent by the pointwise dependence argument and absence of rank-one elements. They would therefore force all evaluations of $D$ into the fixed two-space $(y')^\perp$, contrary to row support three. Differentiating $x^t D y'=0$ now proves the assertion. The map $\dot x\mapsto\dot x^t D y'$ has rank two, and its values must be canceled by the variation of $y'$.

Taking $y=(y',s)$ with free last coordinate gives an irreducible family of rank-one inputs $xy^t\in B$ whose two projective projections have generic differential ranks two and three. We use a dense open of this family, choosing rational representatives locally. Both projections are dominant. Keep the terms active at its general point. The first reads of discarded terms vanish also on its tangents. The remaining output matrices span all twelve outputs and their second reads separate all sixteen second coordinates, by dominance on each side. Indeed the outputs contain $x\otimes\mathbb C^4$ for every general $x$, and a second matrix missed by all the reads would have to be killed by every general $y^t$.

Apply the alternating identity (2) of §2 of the rectangular appendix to two tangents independent modulo the base direction on both sides. The proof of that identity needs only the formula at the rank-one input and the two tangent inputs, with these full ranks. Its right side has rank eight, since the two projected tangent pairs can be tested independently on their respective four-column blocks. If there are $n$ active terms, each pairing on the left factors through a space of dimension $n-4(3+4-1)=n-24$. Thus $2(n-24)\ge8$, giving at least 28 in this last case. This completes the theorem.

## 3. Application at a nonzero row

In the notation of [the pure-point cut](core-cut.md), take $B=L_z\cap\ker\ell$, of dimension nine. View $B$ in $\operatorname{Hom}(K/\langle z\rangle,O)$. It has full support on both sides. The common kernel is zero by dimension. If the image span had dimension three, this would be a full three-by-three space with annihilator consisting of matrices of rank at most one. But projecting a rank-at-least-three anchor modulo $z$ gives a normal of rank at least two. The theorem therefore gives $c(B)\ge27$.

All first reads on $I=\operatorname{supp}u$ vanish on $B$. On the remaining $38-k$ active labels the second reads on $z\otimes J$ have rank exactly three. They kill $z\otimes j$. If they killed a two-space on this column, the supporting active labels for that two-space would be contained in $I$, and their first reads on $L_z$ would have rank at most one. This contradicts [the physical row inequality](../pencil/rows.md). Since $B$ kills $z$, three second-input corrections can therefore be eliminated. It follows that

$$
38-k-3\ge27,\qquad k\le8 .
$$

In conjunction with the cut, this leaves only $(k,t)=(7,2),(8,2),(8,3)$ for the size of the pure support and its output dimension modulo $O\otimes j$.

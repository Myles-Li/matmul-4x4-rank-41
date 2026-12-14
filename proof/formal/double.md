# The two projections and the fourteen-dimensional bound

This is a guide to the proof of `Ten.System.impossible`. We give the dimension arguments in detail and identify the supporting lemmas for the longer eliminations. The construction in [the geometric manuscript](../core/exclude-six.md) uses a scheme of length twelve. Here the dimension twelve is obtained by calculations on homogeneous polynomials and their duals.

Let $f,j:S\to K$ denote the two vector maps of the [coefficient system](system.md). The pair embeds the six-space $S$ in $K\oplus K$. Each nonzero scalar combination has rank at least three, by `TenLarge`. The two symmetric projections of a tensor $T$ are $fT,jT$. The space $\mathcal T$ of these pairs has dimension ten.

## Two counts in degree five

Write the two equations of $S$ as pairs of linear forms. Their eight quadratic multiples are independent. This uses the nonzero polynomial determinant of the two equations in `TenFree`. Since the space of pairs of quadrics has dimension twenty, two further quadratic equations suffice to cut out $\mathcal T$ in the dual space. Take the multiples of all four equations in degree five. There are $2\cdot35+2\cdot20=110$ generators in dimension $2\cdot56=112$. Relations from two-by-two minors supply ten independent dependencies, checked in `TenRelations`, `TenIndependent` and `TenTwelve`. The solution dimension is at least twelve.

A matched pair satisfies


$$
T,U\in\mathcal T,\qquad fT+jU=0.
$$


At the level of coefficients the condition is $f(s)+j(t)=0$. The dimensions at the coefficient and tensor levels are eight and eleven. In degree five the matching condition leaves three components, in dimension $3\cdot56=168$. The two copies of the equations give 220 generators. The relation space has dimension at least 64, so this solution space too has dimension at least twelve. A subtlety is that a family of 64 skew relations may lose rank on specialization. The proof in `DoublePerturb` through `DoubleLower` deforms the equations towards an explicit family where the relations are independent. On the line of deformation the composite of the two maps remains zero. The lower bounds on the ranks at the two endpoints hold simultaneously at a general parameter by nonvanishing of minors. Thus the original generator rank is at most $220-64$ even in the exceptional case.

The reverse bounds and the isomorphisms under contraction at $y$ are proved in `TenBounds`, `TenEqual`, `DoubleExact` and `DoubleRealize`. In degree three both spaces have dimension twelve. In particular the kernel of contraction on matched cubics has dimension one. Write $z$ for its generator. There are two actions by commuting operators on twelve-spaces, one from each construction. Contracting the unique next-degree lift by $a$ gives the operator indexed by $a$, with the identity at $y$. The two maps from the matched space to the ordinary space intertwine the actions. The four shifts of $z$ are independent by `DoubleFaithful`.

## Pairs of physical matrices

The [row bound](rows.md) applies to the dual actions. The equation is obtained by using the words of the two matched components and contracting against the two coefficient functionals, as in `LinkTraces` through `LinkFormula`. On the kernel of evaluation the response dimension is at most twelve. Relax the equations to require evaluation to factor through the four coordinates given by the shifts of $z$. The evaluation image has dimension at most sixteen. The elementary inputs indexed by $z$ and $M\in L$ have zero physical readout and supply fourteen independent evaluations. The same rank subtraction as for [seven dimensions](seven.md) gives


$$
\dim W\le12+16-14=14
$$


for the space $W$ of pairs of physical matrices. In particular $W$ contains $(B_T(M),B_U(M))$ whenever $T,U$ match and both vanish on the rows of $M\in L$. It also contains sums of such blocks when the two conditions on rows hold after summation. This last form is the linear calculation in `HorizontalWeak`. It is needed to adjust a lift in the first component.

## When every projection is onto

Here is the route to the contradiction in `VerticalExclusion`. For each finite slope $a$, write $D_a=\{x:(x,ax)\in S\}$, using the two vector coordinates of $S$. The two defining equations restrict to a pencil of surjections onto a two-space. Each $D_a$ is a plane and any three distinct ones span $K$. Indeed the two dual embeddings for two different parameters have different images, since otherwise there would be a singular member in the pencil of isomorphisms. Their intersection has dimension at most one. A vector common to these images and a third image would be a combination of the two embeddings on the same argument. Each value would have to lie on that intersection line, contradicting injectivity for every pencil member.

For each slope the tensor space has a nonzero member with $jT=a fT$, by the matched dimension calculation in `SlopeCut`. Its nonzero projection has image in $D_a$. A pencil of symmetric maps supported on this plane always has a member of rank at most one. Excluding slopes with such a pure tensor and finitely many slopes with a lost anchor condition, the scalar section thus has dimension one and rank two.

The finite support argument of `SlopeFinite` now applies. Four regular slopes with the same word support would give four planes, any three spanning $K$, each carrying a first kernel of dimension at least four on that support. The support contains both anchors by convention. The estimates for this assertion and the contradiction are `CohortPlaneHeavy` and `Budget.no_four`. There are only finitely many supports. Hence infinitely many slopes have a pure tensor. Their normalized column vectors form a finite set, since each gives a joint weight in degree three (`SlopeWeight`, `SlopeSpectrum`). Two slopes at one column give a complete fiber there by linearity.

For clarity, the exclusion of that fiber uses a further calculation. Normalize its column $z_0$ by $y(z_0)=1$. On $M\in L$ with $Mz_0=0$, both pure row maps vanish by `VerticalZero`. The mixed tensors give a nonzero combination with vanishing residual row on the same kernel. Its residual on $L$ is $q(Mz_0)$ with $q\ne0$. At most six active labels have first read factoring through $Mz_0$. The word equations give the quadratic identity


$$
W_{\rm out}\big((c_i(a)g_i(a))_i\big)=2a\otimes q(a)
$$


on those labels, with $c_i,g_i$ linear. Here $W_{\rm out}$ denotes the original output map. For a nonzero component of $q$, the vectors of products on its kernel span at least two dimensions by `VerticalThick`. The component itself gives four more dimensions by varying $a$. Thus all six coordinates are filled. If $q$ had rank greater than one, on that hyperplane the output alone would require at least three dimensions, impossible. The six output matrices therefore have rows in a single line. The column count `Column.Cut.six` forces a nonzero second input supported on the exceptional labels, contradicting `VerticalFaithful`. The computations of the residual and the products are in `VerticalInvisible`, `VerticalSquare` and `VerticalValues`.

## A projection of rank three

Change coordinates so that $j(S)=H=\ker v$ has dimension three. Its kernel maps isomorphically by $f$ to another three-space $H'$, possibly equal to $H$. Put $\mathcal C=\{Z\in\mathcal T:jZ=0\}$. There are at least four such dimensions since $jT$ is symmetric on $H$. At most three are visible at $y$, and at most one vanishes there by the two-step kernel bound `DoubleShrink`. Hence $\dim\mathcal C=4$, and the $jT$ fill all six symmetric dimensions on $H$.

The tensors with $Tv=0$ have dimension at least seven, since $Tv\in\ker j$ by symmetry. For any $b$, at least two of these also have $Tb=0$. Indeed $f(Tb)\in H$ is one additional condition on $S$, nontrivial since $f(S)+j(S)=K$. Every tensor with $Tv=0$ has a match since $fT$ is supported on $H$.

Let $W_1$ be the first projection of $W$ and $W_2=\{B:(0,B)\in W\}$. If $Tv=0$ and $T$ vanishes on the rows of $M\in L$, then $B_T(M)\in W_1$. To see the issue, choose a match $U$. On the rows of $M$ this $U$ can still take values in $\ker j$. Two tensors in $\mathcal C$ suffice to cancel those values. Each is chosen on a general plane in $H'$ by imposing one more vanishing on the four-space. Each has rank two and the two planes together span $H'$. The restrictions from $L$ onto maps on either plane are surjective since the two anchor conditions remain independent on its annihilator. The two corrections thus realize any linear map into $\ker j$. The matched pairs with zero first component make these corrections without changing the first block. This proves the asserted inclusion. See `HorizontalPanel`, `HorizontalRepair` and `HorizontalLift`.

## Two words and then one

Choose $b$ general for the finitely many supports and row evaluations involved. On $D=H\cap\ker b$ take two independent local tensors with words $x,x'$, the first having the full support of their span. For every nonzero combination $w$, $D_Mw=0$ on $M\in L$ implies $M H=0$. This uses radial detection, the finitely many kernels chosen for possible word supports and avoidance of the planes contained in them, as in `HorizontalTest` and `HorizontalLocal`.

Let $I$ be the active zeros of $x$ and $t$ the dimension of the first directions $a v$ supported on $I$, in the notation of the [support estimates](supports.md). We can reduce $I$ to an essential subset. Among $M\in L$ killing $D$ there are at least six dimensions, and the kernel of $M\mapsto D_M x$ there has dimension at most $t$. The second word adds at least one dimension. Indeed, if its image were contained in the first, choose such an $M$ not killing $H$ with $D_M x$ of minimal support. Write $D_M x'=D_N x$. Subtracting any scalar multiple of $M$ from $N$ that cancels a nonzero coordinate forces the difference to kill $H$, by minimality. Thus all the cancellation ratios agree. A nonzero combination of the words is killed by $D_M$, a contradiction.

The word images are physical blocks supported on $D$ and vanishing on the retained $I$. Their dimension is at least $7-t$. For $t\ge2$ the maximal section estimate gives at most $6-t$, impossible. Thus at least six dimensions occur in the section of $W_1$ on $D$. A general section in a three-space has dimension at most two thirds of the total there. This gives $\dim W_1\ge9$, hence $\dim W_2\le5$.

On $H'$ choose a new general section. The four-space $\mathcal C$ supplies a nonzero tensor there, whose blocks belong to $W_2$ by the zero first match. Now the lower bound is $6-t$ for the single word, again using the essential subset of its active zeros. The section of the intersection of $W_2$ with the isolated space has dimension at most three. Thus $t\ge3$. If $t=3$ this intersection has dimension five, with maximal row rank two. Every column line therefore carries a nonzero row. This is excluded by `Horizontal.no_three`. For $t=4$ the section has dimension at least two and its blocks span the section plane in the column variable by `HorizontalCarrier`. The last part of the [support estimates](supports.md) rules this out. This finishes `HorizontalExclusion`.

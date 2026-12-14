# How the Lean argument relates to the manuscript

The manuscript and the Lean files address the same notion of exact bilinear rank. They share the passage to complex scalars and the use of two distinguished reads. The formal development replaces some arguments by shorter ones. The [coverage guide](README.md) records which final statements have been checked. A checked conclusion does not certify intermediate claims unique to the manuscript.

## Excluding length 40

[Lower41](Lower41.lean) proves the lower bound of 41 over both fields. The common numerical comparison with the geometric manuscript appears in [Section 86](../proof/formal/profiles.md). The main differences are as follows.

* [Radial data](RowRelations.lean) define the space of row pairs by simultaneous realizability of outputs. Its subspace of actual rows is tracked separately. In [ShortCases](ShortCases.lean) the proof makes an inequality-based case split. Some special values are excluded before that split. The [arithmetic classification](Fifteen.lean) is a separate comparison.
* The [fourteen-dimensional case](ExtnFourteen.lean) uses moving response spaces. The [thirteen-dimensional case](ExtraThirteen.lean) uses a polynomial family and a centered column. The [five-row case](TrioFinish.lean) uses tests on groups of labels, maximal ranks and two overlapping pivot pairs in the independent branch.
* The [coefficient system](../proof/formal/system.md) gives four alternatives in [TwvUnstable](TwvUnstable.lean). An [array calculation](../proof/formal/plain.md) eliminates one alternative. The [row inequality](../proof/formal/rows.md) for commuting operators is the common estimate behind the other three.
* [SevenExclusion](SevenExclusion.lean) and [HorizontalExclusion](HorizontalExclusion.lean) treat the tensor spaces of dimensions seven and ten. For the last case [NineChoice](NineChoice.lean) combines the exclusions in both orientations. [NineExactly](NineExactly.lean) isolates a two-dimensional kernel. The reflected data give a fixed hyperplane.
* [NineSix](NineSix.lean), [NineRealize](NineRealize.lean) and [NineCeiling](NineCeiling.lean) lead from six tensors to commuting operators on a seven-space and an upper bound of nine for a space of physical inputs. [NineExclusion](NineExclusion.lean) concludes by the [comparison of two words](../proof/formal/comparison.md). There is no use of the last point count of the geometric manuscript in this step.

The [statement checks](Rank41Audit.lean) test the final types without abbreviations for the formula or its correctness. The declarations on length 47 in the same file are equivalences and play no role in the proof of the lower bound.

## Excluding length 39

The manuscript proves a result about all eligible pencils in a forty-term formula in [Chapter 12](../proof/pencil/forty.md). For the lower bound of 40 it suffices to exclude a formula of length 39. The formal argument treats this length directly. It chooses a pencil with full support on one side and uses the same point in both orientations.

Write $n$ for the simultaneous kernel dimension in the manuscript, $c$ for the dimension of the residual quotient and $g$ for the restricted test dimension. The names in the source are `simult`, `Q` and `G`. In the Lean structure `Radial` the parameter `n` instead counts all terms.

* [Counts39](Counts39.lean) proves $n\le16$, $c\le4$ and $g>c$ on both sides. It also proves $n\le15$ whenever $3g\le4c+4$.
* [ReverseRows](ReverseRows.lean) gives this last inequality in the orientation with full support.
* The [binary pencil argument](WatchPencil.lean), applied from the other orientation, forces a nonzero pair of inputs on a common column in the full orientation. [LastAxis](LastAxis.lean) treats the point at infinity.
* The [support count](AlignedBarrier.lean) excludes such a pair at length 39 when $n\le15$. This completes [Lower40](Lower40.lean).

## Two additional lemmas for length 40

### An inner space of dimension three

The first bound needed from the [rectangular estimates](../proof/rectangles/rectangle-bounds.md) for a full inner space of dimension three is 31. [InnerThirtyOne](InnerThirtyOne.lean) proves it by extending a hypothetical 30-term formula. The stronger bound of 32 in [Chapter 7](../proof/pencil/rectangle32.md) is a separate assertion.

After permuting the slots, let $D=\ker\beta^t$ be a hyperplane containing the columns of the restricted first matrix. Choose $k$ with $\beta^t k=1$. For an arbitrary first matrix $M$ and second matrix $B$ use

$$
MB=((I-k\beta^t)M)B+k(\beta^t M)B.
$$

The first summand uses the 30 given terms. The second uses 16 scalar products. Four auxiliary terms with zero second read supply four output basis vectors for the missing column direction. These terms leave the identity unchanged. The resulting expression has 50 positions.

At a suitable rank-one input, all 16 complementary positions and at least one more position are silent. At most 33 are active. The four auxiliary positions let the active outputs span the entire output space. The [one-anchor estimate](SilentObservation.lean) requires at least 34 active positions, a contradiction. [PatchSpan](PatchSpan.lean) verifies both the spanning property and the availability of the required tangent directions. The count includes the four auxiliary positions.

### Three parameters and a rank bound

The [column-pair argument](../proof/pencil/pure.md) uses the dimension of a Segre variety. [TernaryPencil](TernaryPencil.lean) proves the required inequality over the complex numbers by linear algebra. Here is the argument.

Let $X,Y$ be finite-dimensional with $X\ne0$. Suppose every nonzero linear combination of three maps $f,g,h:X\to Y$ is injective. For any nonzero subspace $U\subseteq X$,

$$
\dim(fU+gU)>\dim U.
$$

Otherwise $fU=gU$ and the induced endomorphism of $U$ has an eigenvector, contradicting the assumption. Suppose now that $\dim Y\le\dim X+1$. Consider the square linear map

$$
\Phi_{f,g}:\operatorname{Hom}(Y,X)\longrightarrow\operatorname{Hom}(X,Y),
\qquad M\longmapsto fMg-gMf.
$$

If $\Phi_{f,g}(M)=0$, then $Mf$ and $Mg$ have the same kernel $U$. For $U\ne0$ the strict inequality above applied inside $\ker M$ gives $\dim\ker M\ge\dim U+1$. Thus $Mf$ and $Mg$ both have image equal to $\operatorname{im}M$. The same conclusion for $U=0$ follows by injectivity of $Mf$ and $Mg$. Now $f(\operatorname{im}M)=g(\operatorname{im}M)$ forces $M=0$ by the same strict inequality. This proves injectivity of $\Phi_{f,g}$.

Every nontrivial member of the pencil generated by $\Phi_{f,g}$ and $\Phi_{f,h}$ would likewise be injective. A square pencil of positive size over the complex numbers always has a singular member. Hence $\dim Y\ge\dim X+2$.

In [ColumnExclusion](ColumnExclusion.lean) the source has dimension $e$ and the target dimension $3e-f$, where $f$ now denotes the dimension of the space of paired inputs. This gives $f\le2e-2$ whenever the source is nonzero and no nonzero pair has a common column line.

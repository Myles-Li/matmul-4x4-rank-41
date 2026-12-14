# The proof checked in Lean

The accompanying formal development proves the following theorem.

**Theorem.** Suppose $M,B$ range over all four-by-four matrices over $\mathbb C$, the maps $a_i,b_i$ are linear forms, and the matrices $W_i$ are constant. If


$$
MB=\sum_{i=1}^n a_i(M)b_i(B) W_i
$$


for every $M,B$, then $n\ge41$. The same conclusion holds over $\mathbb Q$, in particular for the rational coefficient arrays of the catalogue problem.

The three declarations in `Lower41` are `Rank41.lower41`, `Rank41.lower41_rat` and `Rank41.rational41` in that order. They concern exact bilinear formulas. No restrictions on the numerators or denominators of rational coefficients occur. The theorem excludes lengths zero through forty. It gives no construction of length 41 and does not decide existence at length 47.

## From all lengths to one length

For either field, zero summands may be discarded. A correct formula has a nonzero summand, as seen by multiplying identity matrices. Splitting one such summand into two equal halves increases the length by one and keeps every remaining term nonzero. Thus it suffices to exclude reduced formulas of length forty. This is the direction of `lower_iff` used here. The theorem `Rank41.Nine.no_forty` is stronger than the exact exclusion needed at that step, since it does not require reducedness as an assumption.

A rational formula extends to a complex formula of the same length. Read the values of its linear forms on matrix units, map those values and the output coefficients into $\mathbb C$, and define the extended forms by linearity. The identity holds on all 256 pairs of matrix units by the original identity. Bilinearity gives it on all matrices. This is the proof in `LowerBoundScalarExtension`. The equivalence in `RationalFormulaBridge` identifies rational formulas with the catalogue predicate. The last step is also checked in `Rank41Audit` by giving the coefficient equation directly, quantifying over the arrays and all matrix entries. The existence conjecture at length 47 is never used.

## Structure of the exclusion

This supplement explains the mathematical structure of the source proof. It gives detailed derivations of the alternative final argument and a guide to the longer earlier reductions. References to modules omit the file extension. The formal proofs, including the choices of parameters and the intermediate inequalities used below, are in the Lean sources. The [geometric manuscript](../theorem.md) and the historical studies have a different status. Their arguments are open to independent scrutiny even where they have the same conclusion.

* The selection argument uses the [rectangular theorem](../rectangles/sources.md) through `RectangularRank26`. In particular, the required shape has inner dimension two. The imported lower bound is 26. The proofs through `Lower40` also exclude shorter lengths and provide restrictions on a hypothetical formula of length forty.
* The [radial parameters](profiles.md) reduce the problem to a system with a twelve-dimensional simultaneous kernel. The numerical comparison identifies all fifteen profiles of the geometric reduction. The proof code groups them by inequalities and eliminates some cases before obtaining its final disjunction.
* The [simultaneous equations](system.md) give four alternatives. The [row bound](rows.md) applies to several different systems. It is used in the [seven-dimensional case](seven.md), the [case of two projections](double.md) and the final case. The [uncorrected tensors](plain.md) are treated by a dimension count for arrays of products.
* The remaining tensor space has dimension nine and its coefficient space has dimension five. The [reflected formula](reflection.md) gives a fixed hyperplane. There are [six tensors on that hyperplane](section.md). Adding a single dimension gives a cyclic space with commuting operators. The resulting [bound on physical matrices](envelope.md) and the [support estimates](supports.md) leave two diagonal readings on a common six-space. Their [comparison](comparison.md) gives the contradiction.

In particular the formal exclusion in dimension five does not require the count of points on the incidence curve. In dimension six it obtains the needed spaces by explicit linear maps between spaces of homogeneous forms. Agreement of the final theorems does not imply that Lean has checked the separate intersection calculations in the earlier chapters.

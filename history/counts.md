# Rank sums, restrictions and moving inputs

## 11. Rank sums and equality

Evaluate on matrix units and rearrange the six indices. The resulting identity has rank 64, and each summand contributes at most the matrix rank of its coefficient in the selected slot. Thus $\sum_i\operatorname{rank}A_i\ge64$ in each slot. Equality forces the contributing ranges to fit together without any wasted dimension. This gives much more information than a list of ranks alone.

Following the equality analysis in the [Cloudroom Math campaign](https://github.com/matyasstoch/cloudroom-math/tree/c1afe73b1f6dc3175c702c72a7dffe36a9588ddb), one historical case study examined length 47 with all three sums equal to 64. It ruled out the distribution $(33,11,3,0)$ under the stated simultaneous hypotheses. The four entries count coefficient ranks one through four. Excess in any rank sum needs separate estimates. The [selection argument](../proof/pencil/selection.md) uses the same flattening at length 40.

## 12. Coordinates for completion

For $E=A\oplus S$ as in Route 8, use independent coordinate evaluations on the 47-dimensional space. Sixteen coordinates can be reserved for restrictions that already separate $S$, then extended to a full coordinate system on $E$. Eliminating the anchor coordinates leaves a sixteen-dimensional problem. The convenient remaining coordinates depend on the subspace. One must still find enough rational rank-one points to span the quotient. Positive definite forms and compatible simultaneous operators can be used to test the resulting systems.

## 13. Poles at three

One residual problem uses an integral eight-dimensional core $T=2H$. The local calculation concerns integral tensors with this specific reduction modulo three. It forces a putative decomposition with at most 15 terms over the 3-adic field to use all 15, with a negative valuation somewhere in **each** simple tensor. Rescaling the factors of a simple tensor without changing the tensor cannot remove such a pole. Cancellation of poles between terms remains possible. No general formula is known to contain the required core.

## 14. Rectangular multiplication

Eliminate a row, a column or an inner direction and identify exactly which products remain. The [inner-three restriction](../proof/pencil/rectangle32.md) argues that the $4\times3$ by $3\times4$ product needs at least 32 terms. The separate $4\times2$ by $2\times4$ result of 26 has [a pinned Lean source](../proof/rectangles/sources.md). When two restrictions act on the same original formula, only disjoint expenditures can be added directly. Shared labels are a principal difficulty in block constructions.

## 15. Moving the rank-one input

At $X=xy^t$, the output $XY$ depends on the four entries of $y^tY$. Vary $x$ and $y$ while keeping the formula fixed. Products of diagonal read matrices commute. Alternating two tangent calculations cancels the common quadratic term and leaves a pairing on a quotient of a kernel. This idea, developed from the method of [Jason Yang](https://arxiv.org/abs/2609.14393v3), led from earlier estimates through 37 and 40 to the [simultaneous argument](../proof/core/universal-system.md). The new ingredient is the comparison of the actual coordinates across different inputs.

## 16. Counting simultaneous disappearances

Consider an irreducible projective family of dimension three of pairs $([x],[y])$ that projects dominantly onto each factor. Count the first forms vanishing identically on this one family. Take the maximum over such families and over the three slots. The earlier calculation gave a range from 1 to 12 for putative formulas of length at most 47, using a bound of $t+35$ when $t$ terms vanish. The upper endpoint depends on that estimate. Each value may still contain infinitely many configurations. This classification differs from the three-input deficiency of Route 29.

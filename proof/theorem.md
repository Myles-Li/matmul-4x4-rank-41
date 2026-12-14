# An exact rank lower bound for four-by-four matrix multiplication

**Research manuscript for independent review · December 2026**

## Statement

Let $F$ be a field and let $R_F(4,4,4)$ be the least $r$ for which there are $F$-linear forms $a_i,b_i$ on four-by-four matrices and constant four-by-four matrices $W_i$ such that

$$
MB=\sum_{i=1}^r a_i(M)b_i(B)W_i
                  \qquad\text{for all } M,B\in F^{4\times4}.
$$

Each term uses one product of a linear expression in the first input and a linear expression in the second. Additions and multiplication by constants have no cost in this model.

**Claim.** $R_{\mathbb C}(4,4,4)\ge41$. Consequently $R_{\mathbb Q}(4,4,4)\ge41$.

The implication for rational coefficients follows by testing on matrix units. A rational identity gives the same coefficients on the 256 pairs of matrix units after extension to $\mathbb C$, and bilinearity then gives the full complex identity. The proof below concerns ordinary exact bilinear rank. Limits of formulas and algorithms in characteristic two require separate analyses.

## Plan of the proof

Focus on a putative forty-term formula. Select two of its first-input linear forms and set both to zero. On that fourteen-dimensional space of first matrices the restricted product still has to work for every second input. Rank-one first matrices turn this problem into one about linear spaces attached to the same 38 coordinates. A single rank-one input gives little information. Comparing all of them forces the same coordinates to satisfy several incompatible dimension bounds.

Three features of the argument are useful for auditing it.

* The original forty labels remain available when deriving support bounds. Every later elimination specifies which labels are in use.
* The linear spaces at different rank-one inputs are compared through their actual coordinates. Merely finding an abstract family of spaces with the right dimensions would lose the multiplication identity.
* At the last step a curve has two degree counts. Its projection to the plane of supports has degree four. The vector of formula coefficients on that curve has degree eleven, counted with multiplicity. The product identity bounds the latter degree by ten.

## Proof of the claim

Assume a formula with at most forty terms. We may discard zero terms. A nonzero term can be split proportionally into two nonzero terms to reach any larger length. The [active-length argument](pencil/forty.md) first rules out all lengths below forty. In its last step the choice of which term to split is essential. The selected pencil must carry at least three inactive labels in the refined formula.

At length forty apply [selection](pencil/selection.md) to two original first coefficients. Permute or transpose the factors to use the full-column orientation. By the same active-length argument the annihilator of this pencil has exactly 38 active labels. The [reduction to four paired rows](systems/front.md) now applies. It includes the complete list of fifteen possible tuples and the exclusions of twelve of them. For the other three the simultaneous kernel has dimension twelve and the space of paired inputs and its row space both have dimension four. In particular the contraction determinant is nonzero and no nonzero pair has its columns on a single line.

Apply [the simultaneous construction](core/universal-system.md). Its first three sections use only the radial kernel and the general contraction isomorphism. The identification of the two bundles on a general line in [the plane calculation](planes/point-plane.md) then gives the degree formulas in §4 of the construction. Its symmetric projections reduce the coefficient space to [two possibilities](core/two-projections.md).

* In dimension six, a finite scheme of length twelve and restrictions to varying planes give a contradiction, including all multiplicities. See [exclusion in dimension six](core/exclude-six.md).
* In dimension five, [the last three profiles](core/exclude-five.md) require at least two distinct pure points. The [product tests](core/dead-coordinates.md) exclude every pure point with nonzero row. The [two-point comparison](extensions/zero-pair.md) allows at most one pure point with zero row.

The two alternatives exhaust the possibilities. Thus the forty-term formula cannot exist. $\square$

## How to check the proof

The [proof map](systems/front.md) is the entrance to the first half. For the second half use the [simultaneous construction](core/universal-system.md) and the [last three profiles](core/exclude-five.md). References to parts of another note only use the statements in the cited sections. In particular, the seven-dimensional symmetric obstruction uses the local row calculation in a finite algebra and the lift identity. It does not assume either of the final exclusions.

The special numerical input is the [rectangular lower bound of 26](rectangles/sources.md). The proof relies also on standard results about projective dimension, general differentials in characteristic zero, vector bundles on curves, complete intersections and intersection numbers. The [reading guide](guide.md) explains the notation and how it changes between chapters. The arithmetic checks cover finite ranges and tables. They cannot certify the geometric arguments.

This geometric manuscript is AI-assisted mathematical work for independent scrutiny. The [formal argument](formal/overview.md) proves the same lower bound in Lean using different final reductions. Its verification does not extend to the geometric steps used only here. The existence question at length 47 remains unresolved by both arguments.

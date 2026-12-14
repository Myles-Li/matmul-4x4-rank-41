# Complex rank at least forty and the active length of a pencil

These notes prove that every exact complex bilinear formula for four-by-four matrix multiplication needs at least forty terms. At length forty one can choose two original coefficients in any slot spanning an eligible pencil. Exactly 38 terms remain active on its annihilator, for **every** eligible pencil containing two original labels, counted with multiplicity. This gives the starting point for a separate analysis at active length 38.

## Reading order

1. [The rectangular appendix](../rectangles/rectangle-bounds.md) proves the numerical bounds for small spaces and the support restrictions. The one external rank inequality, $R(4,2,4)\ge26$, is documented in [the source catalogue](../rectangles/sources.md).
2. [Selection](selection.md) proves the existence of a suitable pencil and identifies the active labels. The two generators need not both be original reads in the later geometric arguments.
3. [Radial evaluations](radial.md) defines $f,r,e,g,n$ in each orientation and gives the inequalities from the paired physical rows and the alternating tangent identity. Its projective test (6) connects the orientations.
4. [Column-preserving pairs](pure.md) shows that a pair on one column forces $n\ge16$, and controls the surface case at equality.
5. [Moving planes](planes.md) rules out $f\ge e+2$ for $n\le13$, using independent quadratic equations and differentiation of the multiplication identity.
6. [Four simultaneous slices](four-slices.md) handles long chains of tests linked by a diagonal ratio. Its last section gives an equality test at length 38.
7. [The active-length argument](forty.md) combines these statements and derives the unconditional rank bound by splitting terms. In particular the projective test avoids a separate analysis of the case $n=12$ at length 37.

## Additional results with 38 active labels

* [The inner-three rectangle](rectangle32.md) proves $R(4,3,4)\ge32$. Its §6 bounds the number of coefficients supported on a fixed line by five, with equality requiring full support on the other side. This strengthening is used after the short list. The reduction to the short list itself uses only the bounds of the earlier rectangular appendix.

* [General planes at twelve simultaneous dimensions](planes38.md) proves $f\le e$ at $n=12$. If $f=e\le4$, its determinant assertion uses [the linear family lemma](linear-family.md), which reconstructs just the word at planes through one general point.
* [The physical row inequality](rows.md) applies to a pencil spanned by two independent original reads. It uses the original forty-term formula, including the two inactive labels, to rule out a low first rank on every space of two or more rows at a prescribed column.
* [Large row graphs](graphs.md) excludes the high dimensions by simultaneous slices, interpolation at six fixed rows, and two rectangular substitutions. The opposite orientation may have deficient column support.
* [Two physical multipliers](intrinsic.md) proves an obstruction to products inside a space of squares by comparing the images of two injections. [The binary determinant](test-pairs.md) applies it to the test space at input dimension at most six.
* [Comparing two radial parameters](parameters.md) and [the cubic exclusion](cubic.md) imply $n\le15$ in a full orientation, including the case of a rank-deficient opposite orientation.
* [Fifteen numerical cases](profiles.md) gives a necessary list for a hypothetical length-forty formula. At simultaneous dimension twelve, the first three rows have a nonzero contraction determinant by the general-plane argument.

## Reproducibility

Run the following from this directory with Python 3.9 or later. No third-party packages are used.

~~~text
python -B verify.py
python -B ../rectangles/verify.py
~~~

[The finite check](verify.py) verifies links and the integer ranges for the column-plane and final active-length arguments. The initial inequalities for $m\le37$ leave 36 tuples, all at $m=37$. The two graph tests remove five, the four-slice inequality removes three and the reverse test removes 25. The three remaining tuples are addressed by the equality argument in the proof. The calculations can also be followed directly from the inequalities there. These scripts check finite arithmetic and local consistency only. The mathematical arguments require independent review.

At $m=38$ the same initial inequalities leave 193 tuples. The additional exclusions leave nine at $n=12$, five at $n=13$ and one at $n=14$. The check compares the complete tuple set against the table in [Fifteen numerical cases](profiles.md).

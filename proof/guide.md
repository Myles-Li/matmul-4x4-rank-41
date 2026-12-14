# Reading guide and notation

## What is being counted

For a single physical input $B$, a formula reads one scalar from $B$ at each label. The entire list is the word $V(B)$. The coordinates of an arbitrary word in the same ambient space need not come from an input. This distinction is important. In the proof, multiplication of words by several diagonal matrices can force them back into the physical subspace.

Here are the main symbols. Letters can be reused for local objects in individual calculations.

| Symbol | Meaning |
|---|---|
| $O,K,J$ | The four-dimensional output-column, inner and row spaces. Several early chapters use $R$ for $J$. |
| $M,B,C$ | First matrix $K\to O$, second input in $K\otimes J$, output test in $O^*\otimes J^*$. In the symmetric system $C$ instead denotes a symmetric matrix. |
| $a_i,V_i,W_i$ | First linear form, second linear form and output matrix of term $i$. The test read is $C\mapsto\langle C,W_i\rangle$. |
| $D_M$ | Diagonal matrix of the active first reads at $M$. |
| $S,L$ | The two-dimensional span of two first coefficients and its annihilator in the first slot. |
| $Y,P_y$ | For $y\in K^*$, the hyperplane $\ker y$ and the space of $x$ with $xy\in L$. At general $y$ the latter has dimension two. |
| $F,U_y$ | Paired physical inputs and equivalent word coordinates at a general $y$. Later $F$ also denotes a specified linear lift. |
| $E,\mathscr E_y$ | Paired rows and their intrinsic realization as maps into label space modulo physical words. |
| $\mathcal S,\mathcal T$ | Span of the intrinsic row spaces and span of the tensors representing local words. The map to the actual word is denoted by $\pi$. |
| $f,r,e,g,n$ | Dimensions of the paired inputs, ordinary rows, paired rows, restricted returning tests and simultaneous kernel, respectively. |

The word **general** is used in its algebraic-geometric sense, on a nonempty Zariski open set of an irreducible parameter space. Where there are multiple components, the specified component is used. A support is the set of indices where a vector has nonzero entries, or the union of those sets over a space of vectors. When referring to a matrix, column or row support means the vector space spanned by its columns or rows. All dual pairings are bilinear, including over the complex numbers. A plane in a vector space has vector dimension two unless described as projective.

## Why there are two counts

An earlier case analysis and the [shorter reduction](systems/front.md) apply the same restrictions in different orders. The early list had 18 tuples. Of these, eight fail $f\le e$ at $n=12$, proved in [general planes](pencil/planes38.md). The remaining ten occur in the new list. The shorter reduction postpones five small cases until [the small square argument](systems/small-square.md). Thus its own list has $18-8+5=15$ tuples. It is derived from scratch and does not assume that the earlier list was exhaustive.

| Earlier numbers | Conditions | Treatment |
|---|---|---|
| 1, 2, 9 through 12, 16, 17 | $n=12,\ f=e+1$ | General planes |
| 3, 5, 6, 13, 14 | $n=13,\ f=e+1$ | [One extra dimension](extensions/case13.md) |
| 4, 7, 8 | $n=12,\ f=e=4$ | [Last three profiles](core/exclude-five.md) |
| 15 | $n=12,\ f=e=5$ | [Five paired rows](rectangles/profile.md) |
| 18 | $n=14,\ f=6,\ e=4$ | [Two extra dimensions](extensions/case18.md) |
| Deferred in the new list | $n=12,\ f=e\in\{2,3\}$ | Small squares |

These counts refer to necessary numerical data of a hypothetical forty-term identity. They say nothing about the proportion of possible 47-term formulas that have been ruled out.

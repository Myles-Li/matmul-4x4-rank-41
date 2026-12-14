# Comparing the counts and the evidence

## A guide to the different numbers

| Count | What is counted | What would settle that question |
|---|---|---|
| 34 routes | Historical methods, often overlapping | A construction or proof can use any combination |
| 12 classes | Maximum simultaneous vanishing in Route 16 | Cover every allowed family or use a stronger restriction |
| 16 skew classes | Two skew tests in Route 21 | Enforce the sixteen actual outputs in the same coordinates |
| 16 deficiency classes | Missing dimensions after three physical inputs in Route 29 | Eliminate all remaining triples or construct a correct table |
| 18 and 15 cases | Two stages of the argument at length 40 | The proof gives the [case correspondence](../proof/guide.md) |
| 5 and 6 | Dimensions in the last three cases at length 40 | Use the [two symmetric alternatives](../proof/core/two-projections.md) |

## How a weight exclusion changes a rank bound

In common-basis coordinates, remove the diagonal of the product span and call the resulting space $S_0$. At 47 independent products its dimension is 31. For a diagonal matrix $D$ of independent variables, define the weight $k$ as the rank of $M\mapsto MD-DM^t$ on $S_0$ over the rational function field. The accompanying study of signed determinants and weights proves $k\ge19$ for lists that recover multiplication. Stronger case calculations are identified separately there.

Suppose one could exclude **all** weights through $K$ at every common basis of every valid padded list, for $16\le K\le31$. A formula of length at most $2K-15$ would leave at least $2(31-K)$ places. Choose $31-K$ distinct unordered pairs of coordinates. Adjoin both off-diagonal units in each pair, skipping dependencies, and complete the independent list to length 47. On the chosen pair $i,j$, the matrix $t_i E_{ij}+t_j E_{ji}$ is in the kernel for $D=\operatorname{diag}(t_1,\ldots,t_{16})$. These matrices are independent, so the weight is at most $K$, a contradiction. Thus the conditional rank bound is $2K-14$.

This is the origin of a two-unit gain per additional **fully excluded** weight. It depends on arbitrary padding by zero-output products. In particular, the hypothetical thresholds 27 and 28 would yield 40 and 42 respectively. The lower bound of 41 is obtained by a different argument.

## Which checks distinguish a formula?

A rank calculation for a fixed pair of lists can determine exactly how many outputs they recover. For a proposed formula with all three lists present, matrix-unit evaluation is decisive. A rank obstruction on every member of a particular family has a different scope. The unresolved part of the 47 problem is the collection of all other choices of products.

The accompanying texts give longer arguments on four-term inputs, signed determinants, [reconstruction from incomplete data](reconstruction.md) and [recovery from planes and operators](operators.md). These historical studies have their own hypotheses and review boundaries. Their arithmetic checks do not certify the geometric steps of the main manuscript. The [source notes](../proof/rectangles/sources.md) identify the one external numerical rank bound used in that manuscript.

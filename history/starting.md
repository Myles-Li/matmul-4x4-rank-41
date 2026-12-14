# From known formulas to a smaller problem

This appendix records 34 lines of investigation. The numbering follows the research notes so that a method keeps its number even if a later argument supersedes it. These accounts distinguish exact reformulations, restricted exclusions and exploratory ideas. The lower bound of 41 has a [geometric argument](../proof/theorem.md) and a [formal proof](../proof/formal/overview.md). Neither relies on unproved claims in this historical account.

Write a term as $a_s(X)b_s(Y)W_s$. A **label** is the index $s$ of one product. The same formula can be written $\operatorname{tr}(XYZ)=\sum_s a_s(X)b_s(Y)c_s(Z)$, where $c_s(Z)=\operatorname{tr}(W_s Z)$. This convention transposes the output coefficients when the third linear form is written in coordinates. It permits cyclic permutations of the three slots. Over the complex numbers the pairing is bilinear.

## 1. Lifting a binary formula

The [AlphaTensor construction](https://doi.org/10.1038/s41586-022-05172-4) supplies a 47-product control in characteristic two. Fix a binary solution $x_0$ of the coefficient equations $F(x)=0$ and lift the coefficients to integers. A lift modulo four has the form $x_0+2v$. It has to satisfy

$$
(DF)_{x_0}v=-F(x_0)/2\pmod 2 .
$$

The recorded calculation found an inconsistent linear system at the selected binary point. A left null vector pairing nontrivially with the right side witnesses this obstruction. It applies only to lifts of that point. A rational solution may reduce to another point or may have poles at two. Route 24 studies poles at two. Route 13 describes a related obstruction at three.

## 2. Editing the rational 48-product formula

Start with the [Dumas, Pernet and Sedoglavic formula](https://arxiv.org/abs/2506.13242). Recombining the outputs of fixed products amounts to solving linear equations. If their span loses a required scalar output after deleting a label, no choice of the remaining output coefficients can repair the deletion. Changing the two input forms can enlarge that span. This distinction led to exploring larger spaces shared by several formulas in Route 17.

For an exact final test, evaluate on all pairs of matrix units. There are $16^2=256$ input pairs, each with 16 entries to compare. Bilinearity makes these 4096 scalar checks sufficient, including those where the required entry is zero.

## 3. Designing a formula by its support

The three slots can be represented by the three vertex classes of a graph. Arranging that each chosen edge belongs to one triangle controls unwanted mixed coefficients. Low ranks of the edge weight matrices are an additional constraint. In the recorded construction six rational parameters specify 32 products while the residual tensor is supported in three spaces of dimension eight. This gives an exact route to 47 if a residual tensor admits 15 rational products. The recovered examples use 16 more products.

In one six-parameter family the residual tensor splits into eight smaller blocks. Four discriminants govern whether each block splits into two rational terms by this construction. The associated study reports a Zariski-dense set of rational parameter choices satisfying all four nonzero square conditions. It also obtains a six-dimensional image under invariants of the allowed changes of basis. This dimension concerns the family. For earlier parametrizations and infinitely many inequivalent rational algorithms see [Li, Wang and Hu](https://arxiv.org/abs/2607.15069v2).

## 4. Freezing a core

In one experiment the 32 terms with three rank-one coefficient matrices were fixed and the other 16 terms varied. After removing the internal rescalings, a local calculation at the known point gave a smooth four-dimensional complex family. Moving on that family, exploring a different component and changing the 32 frozen terms are distinct operations. A local dimension count does not decide whether another component contains a 15-term completion.

## 5. Varying the core along a curve

A two-point deformation gives a quadratic family $Z(t)$ of format $8\times10\times8$. The calculation for that family gives rational rank at least 16 for rational $t\ne1$. For $t\ne0,1$ this prevents completing its prescribed 32 products with 15 more. The model ceases to describe the same completion problem at the exceptional parameters. Route 31 takes a different residual family to the complex numbers.

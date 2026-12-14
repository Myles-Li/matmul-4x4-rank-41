# What several tests can recover together

## 17. Moving between exact formulas

Five related rational formulas of length 48 were used to form a common span of the second and third factors $b_i\otimes c_i$. In the chosen orientation this span has dimension 64. The restricted exclusion allows new rank-one points anywhere in that span, yet still requires 48 products there. It therefore goes beyond deleting a label from a fixed formula. An algorithm using products outside the span is unaffected.

A separate test of local replacement illustrates a computational hazard. When passing from $x^tMx$ to monomial coefficients one keeps $M_{ii}$ on the diagonal and adds $M_{ij}+M_{ji}$ off it. Doubling the diagonal can change rank after multiplication by a variable. For instance $x^2+xy$ and $xy+y^2$, multiplied in turn by $x,y$, give rank three in degree three. Doubling the square coefficients gives rank four. In the larger calculation the proposed rank 120 was withdrawn. The corrected 108 matrices from three sample formulas, four arrangements and nine conditions per arrangement have ranks 112 in twelve cases and 116 in the other 96. A separate argument excludes the specified eight-for-seven replacement on five sample formulas with only the allowed compensating changes. It does not restore the earlier exclusion on an open set.

## 18. Correcting approximate multiplication

A family with 46 products can approach multiplication in a limit. The [Smirnov family](https://arxiv.org/abs/1412.1687) gives a concrete control for this distinction. For its specified parametrization $F(t)$, the recorded obstruction concerns the difference

$$
T-(U\otimes V\otimes W)F(t),\qquad t\ne0 ,
$$

where $T$ is the multiplication tensor and the three linear maps can vary. The difference still requires at least two simple tensors. This prevents one extra product from repairing that family after the allowed transformations. Changing terms separately is a larger problem.

## 19. Coordinating three sets of 31 anchors

Start with a shortest rational formula of length at most 47. Each of the three lists of paired products is independent, since a dependence would eliminate a term by changing the third factors. The [simultaneous enlargement](dictionaries.md) reaches exactly 47 nonzero terms while retaining independence in all three pairings by replacing two terms at a time by three. In each slot choose sixteen labels whose forms are a basis. Contraction against their dual basis shows that the complementary 31 products in the other two slots are independent modulo the outputs.

The historical simultaneous selection argument sought three sixteen-label bases whose union covers at least 46 labels. In that arrangement at most one label is an anchor in all three lists. The selections must correspond to the same terms and coefficients. Three unrelated completions give no formula. An independent [reduction by iKzN](https://github.com/lefttosolve2/open-math-agents/pull/267261) also studies eliminating the output coefficients after the input forms have been fixed.

## 20. Twenty-five prescribed slices

Take $e_1,\ldots,e_4$ standard and $e_5=e_1+\cdots+e_4$. For a bilinear map $F$ let $M_{ij}$ be the operator $Y\mapsto F(e_i e_j^t,Y)$. The recorded equivalence with $F(X,Y)=H(XG(Y))$ for invertible rational $G,H$ uses all of the following.

* All 25 operators have rank at most four.
* For each of the five values of $j$, the images for $1\le i\le4$ together span the full output.
* The sixteen operators with $i,j\le4$ have zero common kernel.

The fifth row and column test the compatibility of factorizations. The last two requirements prevent a low-dimensional image or an invisible input direction from passing on ranks alone.

## 21. Two skew ranks and a counterexample

At a common basis, identify the sixteen chosen products with diagonal units. Skew parts of the other products, measured at two sets of weights, give a classification with indices 16 through 31. A list of 47 rational pairs was constructed in the lowest class with all 94 coefficient matrices invertible. It uses every coordinate in the chosen basis. Yet the span of the pairs has dimension 47 and adjoining the sixteen required outputs gives dimension 61. Exactly $47+16-61=2$ independent outputs are recoverable. This example explains why full support and an extremal skew rank can coexist with a large output defect.

# Algebra encodings and cyclic compatibility

## 30. Encoding one multiplication in an algebra

Choose linear maps $u,v$ into a finite-dimensional algebra $A$, and a linear decoder $D$, such that $D(u(X)v(Y))=XY$. Coordinatewise multiplication in $\mathbb F^r$ recovers the usual rank model. More general choices include convolutions, polynomial interpolation and evaluation on curves. The recorded estimates give dimensions at least 30 for unital commutative associative encodings in characteristic zero and 31 in the Frobenius case. To turn an encoding into an algorithm one must count the products needed by its multiplication on the chosen inputs. Dimension alone does not supply this cost.

The historical work reports stronger estimates with additional hypotheses. If either encoding sends some rank-one input to a unit, possibly after extending scalars, the recorded dimension bound rises to 32. For a product of truncated univariate algebras one can divide out the common initial powers in each channel. The effective dimensions still sum to at least 32. Charging $2d-1$ for a channel of length $d$ therefore requires at least seventeen channels to stay within 47 products.

A separate study concerns ordinary univariate polynomials. If the two linear encodings have degrees at most $d,e$ and a linear decoder sees their full product, the study reports that $d+e\le46$ is impossible over $\mathbb C$, hence also over $\mathbb Q$. Injectivity gives $d,e\ge15$. Up to exchange and padding, the nine cases run from $(15,31)$ through $(23,23)$. This rules out the indicated low-degree interpolation model only. The degree estimate does not count the cost of arbitrary restricted polynomial multiplications.

## 31. Transport around three edges

One balanced choice of 32 terms leaves an eight-dimensional residual problem with a cyclic organization. Its rational obstruction used a final arithmetic step that ceased to work after extension to the complex numbers. In the complex treatment, compare the lifts of the same data on each of the three edges and return to the initial edge. The required values there are inconsistent. This yields the stronger restricted conclusion that the balanced residual needs at least 16 products even over the complex numbers.

The advancement here concerns the field of definition. An arbitrary formula can avoid those 32 terms. This route and the 31 anchors of Route 19 share a number by coincidence.

## 32. The same multiplier in all three slots

Write the three matrix spaces as maps between consecutive four-dimensional spaces in a cycle. Choose general lines with generators $v_i$. In slot $i$ with next vertex $j$, restrict to the three-dimensional space

$$
N_i=\{v_i u : u(v_j)=0\}.
$$

Let $A_i$ denote the vector of reads and $\mathcal A_i$ its full image. A common vector $\lambda$ satisfying $\lambda\odot A_i(N_i)\subseteq\mathcal A_i$ for all three slots must be constant across the labels in the setting of the argument. This uses the compatibility of the three tests at the same lines. It also has versions for length 48, so the multiplier identity alone cannot separate the two lengths.

## 33. Recovering labels from three rank-one tests

Work over an algebraically closed field of characteristic zero. Assume nonzero terms and no repeated projective triple. In each slot choose a general plane $P_i$ of inputs and form

$$
M_i(\bar\lambda):P_i\longrightarrow\mathbb F^r/\mathcal A_i,\qquad
 X\longmapsto \lambda\odot A_i(X)\bmod\mathcal A_i .
$$

Adding a constant to $\lambda$ has no effect. At length 47 this gives three $31\times2$ matrices of linear forms in a **common** space of dimension 46. For a multiplication formula under these hypotheses, the reconstruction argument identifies the joint projective rank-at-most-one locus with the 47 coordinate points modulo constants. It requires corresponding compressed data at the outset. Some incorrect tables also allow their labels to be recovered. A separate output test remains essential.

## 34. Exterior products and missing anchors

The exploratory approach starts with $L_x(y)=xy$. Its commutators are known before any formula is chosen. Factor the corresponding alternating expressions through residual spaces from two different pairs of slots. Eliminating an unknown factor gives necessary kernel tests with 28, 29 or 30 independent anchors modulo the output space. A proposed recovery with 29 anchors depends on two further injectivity tests. Degenerate kernels and rational splitting remain issues. These claims are research leads pending fuller verification.

Together, Routes 19, 25, 28, 33 and 34 ask successively whether a partial pair space can be extended, whether the three extensions use the same labels, and whether those labels compute every required output. Passing the earlier tests leaves the later ones to be checked.

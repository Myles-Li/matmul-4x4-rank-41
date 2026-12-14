# Forty terms are necessary, and every eligible pencil has 38 active labels

Over $\mathbb C$, the exact tensor rank of four-by-four matrix multiplication is at least 40. In an exact formula of length 40 every slot admits an eligible pair of original reads, and every such pair has exactly 38 active labels. We prove these statements together. The stronger lower bound of 41 requires separate work at 38 active labels.

We use [Selection](selection.md), [Radial evaluations](radial.md), [Column-preserving pairs](pure.md), [Moving planes](planes.md), and [Four simultaneous slices](four-slices.md). The active-length assertion below also applies to auxiliary pencils having at least two inactive labels with multiplicity.

## 1. Two restrictions on row graphs

First take an arbitrary forty-term formula with all terms nonzero and an eligible pencil. Use either orientation, and let $u=\dim G^+$. We record two exclusions.

**Four rows, five paired rows, $u=9,\ f>3$.** In the notation of the vertical inequality of [Radial evaluations §2](radial.md), $J$ has dimension three. The lift of any $C\in G^+$ is given row by row by one map $K:J\to R^*$, since (1) there determines all four coordinates of every successor row. On the twelve-space of tests with rows in $J$, the radial equation $p^t C=K(x^t C)$ imposes exactly $\dim(J+KJ)$ conditions. Thus $KJ\subset J$ and $G^+$ is the entire nine-dimensional space defined by that equation. It is invariant under the row action of $K$, which is diagonalizable there since the words are acted on by $T$. In a basis of column arguments beginning with $x,p$, the other two rows are free, so $K$ itself is diagonalizable.

Each eigenrow $v$ of value $\mu$ then gives all tests $a v^t$ with $a\in(p-\mu x)^\perp$, supported on the corresponding diagonal group. All tests supported there have columns in the same hyperplane. This hyperplane is fixed by its support, hence $P$ contains the fixed line of $p-\mu x$. There is at most one such line since the total anchor column support has dimension at least three. Thus $K$ is scalar, say $\mu$. Equation (1) gives rows of $B_p-\mu B$ in $J^\perp$, of dimension one. The difference has columns in $Y$, so the space of differences has dimension at most three. Since $f>3$, this would give a physical input eigenword.

**Four rows, four paired rows, $u\ge11$.** The same row action $K$ now has domain all of $R^*$. The ambient radial space $\mathcal H$ has dimension twelve, with $G^+$ of codimension at most one. A two-step Jordan chain for $K$ gives nested spaces $\mathcal H_1,\mathcal H_2$ of dimensions three and six by restricting the rows to the first one and two members of that chain. The action of $K-\mu I$ on the latter has kernel and image $\mathcal H_1$. Put $D_i=G^+\cap\mathcal H_i$. The two subspaces $D_1,(K-\mu I)D_2$ of $\mathcal H_1$ have dimension sum $\dim D_2\ge5$. A nonzero intersection gives a word in both the image and the kernel of $T-\mu I$, impossible. Hence $K$ is diagonalizable.

An eigenspace of dimension $a$ gives at least $3a-1$ independent tests supported on its group. Conversely every supported test lies on these eigenrows. Thus if their fixed total column dimension is $b$, then $ab\ge3a-1$. In full column support $b\le2$ by the argument of [Radial evaluations §4](radial.md), which used only the fixed group and the radial equation. Hence $a=1,\ b=2$, yet at most two groups can have a column plane. This cannot supply four eigenrows. In deficient support choose $p$ on the common annihilator line as there. Every nonzero diagonal group has $b\le1$, again impossible. A single zero eigenvalue would make $K$ scalar and force $B_p=\mu B$ for every $B\in F$, contrary to eigenword avoidance when $f>0$. At $m\le38$ we always have $f>0$.

## 2. The active length

Suppose $m\le37$. Apply (2) of [Radial evaluations](radial.md), (7) and (8) of [Column-preserving pairs](pure.md), and (9) of [Moving planes](planes.md). We give the short arithmetic argument as well as an [integer check](verify.py).

We have $u\ge7$, hence $e\le5$ by the vertical bound. Also

$$
e+n+24-m\le g\le\min(7,2(f+m-40)).
$$

For $m\le36$ this is impossible.

* At $n\le13$ we get $e\le g\le2e-6$ since $f\le e+1$.
* At $n=14,15$, $u\ge10$ gives $e\le4$. Now $f\le2e-2$ gives $e+2\le g\le4e-12$.
* At $n=16$, $u\ge12$ gives $e\le3$ by the vertical bound and the second graph exclusion. Since $f\le2e$, we get $e+4\le g\le4e-8$.
* For $n\ge17$, $e+5\le g\le7$ gives $e\le2$, but $f\le3e$ gives $g\le6e-8$.

Now $m=37$, so $u=n-5,\ c=f-3$. The following are necessary conditions in each orientation.

* At $n=12,13$ we have $f\le e+1\le6$ and $g\ge e-1\ge f-2$.
* At $n=14,15$, $u\ge9$. The vertical bound allows $e=5$ only at $r=4,u=9$, and $g\ge6$ there implies $f\ge6$, so the first graph exclusion applies. Thus $e\le4,\ f\le2e-2\le6,\ g\ge e+1>f-3$.
* At $n=16$, $u=11$. The vertical bound and the second graph exclusion give $e\le3$. Since $f\le2e$, we get $e+3\le g\le4e-6$, forcing $e=3,\ f=g=6$.
* At $n\ge17$, $e+4\le g\le7$, so $e\le3$. If $e=3$, necessarily $r=3$ by $u\ge12$, and $g=7$ requires $f\ge7$. This is impossible by [the four-slice test](four-slices.md). Otherwise $e+4\le g\le6e-6$ forces $e=r=2,\ f=g=6,\ n=17$.

In particular every direction has $f\le6,\ g>c$. The opposite direction must contain a column-preserving input pair by the projective test (6). Indeed without one, for $\ell=0$ it gives $g\le c$, and for $\ell>0$ it gives $\ell\le c-1\le2,\ 3g\le3c+\ell-1$, also implying $g\le c$. Interchanging orientations and applying (7) and its proof, both have $n\ge16$. Thus both have $f=g=6,\ c=3$.

For this equality the inequalities (5) of [Radial evaluations](radial.md) force $\rho=h=0,\ j=3,\ \ell=6$. Indeed $h\ge2\rho$ while $6-\rho\le2j\le6-2h$. Choose the full-column orientation. We obtain $\mathcal K=Z\otimes J_0$ inside the opposite six-dimensional $F'$, so equality holds and $r'=3$. Necessarily $e'=3,\ n'=16$. Every pure element of this block has a mate on the same column by (5) and the argument following it. The three independent rows at a general $z\in Z$ contradict [Column-preserving pairs §3](pure.md). In fact such a $z$ avoids every proper space on the finite list of physical column supports, since $Z$ itself is contained in no fixed proper subspace at general flags, by full column support.

This excludes $m\le37$ in a forty-term formula for any eligible geometric pencil. In particular an eligible pair of original reads has exactly 38 active labels.

## 3. Passage to an unconditional lower bound

If a shorter formula exists, discard all zero terms and split nonzero terms into proportional nonzero summands to obtain length 39. To ensure that a chosen pencil contains three labels after one more split, first form any forty-term refinement. By [Selection](selection.md) it has an eligible pair in the first slot. Both coefficient directions were already present at length 39. Instead split one term in the chosen pair in that length-39 formula. The resulting forty-term formula has an eligible pencil with at least three inactive labels, contradicting §2. This proves the exact rank bound.

A further consequence is that an original coefficient of rank at least two occurs at most twice in any slot of a forty-term formula. Otherwise a general auxiliary pencil through it would have at least three inactive labels. Such a pencil can have an invertible generator and avoid the projective rank-one locus, since lines through the fixed coefficient form a projective fourteen-space and those meeting the rank-one locus have dimension at most six.

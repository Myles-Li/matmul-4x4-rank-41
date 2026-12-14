# From forty labels to a normalized system

This chapter locates the first case divisions of the formal argument. We give the final arithmetic of the one-extra-word and five-row cases because the normalizations there differ appreciably from those in the geometric manuscript.

## Common radial data

Write a formula as $WD_M V(B)=MB$, where $D_M$ is diagonal with entries the first reads $a_i(M)$, $V$ records the second reads and $W$ forms the linear combination of the output matrices. Take the two original first reads selected by the pencil argument. Their joint kernel $L$ has dimension fourteen. In one orientation the two coefficient matrices have full combined support on the $O$ side. The trace identity also allows the reflected orientation in which the first matrix is transposed.

Choose rank-one matrices $X=xy,\ P=py$ in $L$ with $x,p$ independent and $y\in K^*$. In this paragraph suppress the two chosen labels. There are 38 remaining labels and both diagonals $D_X,D_P$ are invertible. The simultaneous kernel is


$$
\ker(WD_X)\cap\ker(WD_P).
$$


It contains $V(\ker y\otimes J)$, of dimension twelve. Lean multiplies these words by $D_X$, so that `simult` in `SimultKernel` is the common kernel of $W$ and $W D_P D_X^{-1}$ on active words. The space $U_y$ of paired inputs consists of $B$ with $D_P D_X^{-1}V(B)=V(B')$ for some $B'$. Both $B,B'$ have columns in $\ker y$, by exchanging the two diagonals in the product. In the formal argument $(h_1,h_2)\in E$ means that for every $u\in O$ there exists an active word $w$ with $Ww=u\otimes h_1$ and $WD_PD_X^{-1}w=u\otimes h_2$. This space contains every $(cB,cB')$. Its first projection is $H$. The span of the pairs actually obtained has a separate name, `actualRows`, in the formal argument. Write $n,f,e,h$ for the dimensions of the simultaneous kernel, $U_y,E,H$. The geometric tables use $r$ for the dimension of the first projection of the actual rows. The formal parameter $h$ agrees with it whenever the two row spaces coincide.

The selection used in `NineChoice` imposes all fixed rank maxima and avoidance conditions in both orientations at once. In particular the label subsets in these tests range over finite sets before the point is chosen. The theorem `Radial.low_twins` gives the bound fifteen on both simultaneous dimensions. Its proof includes varying the incidence point twice if the bound fails, in `HighFlag.impossible`. A nonzero pair on one column line is excluded in `Short.no`. The reverse estimate `Short.reverse` bounds the dimension of the returning tests by the quotient dimension when the latter is at most four.

At $n=12$, `Poles.actual_le` gives $f\le\dim(\text{actualRows})\le e$. In the square cases $f=e\le4$, the theorem `FinalChart.normal` gives a contraction $c$ inducing a bijection $U_y\to E$. This is a consequence of the moving-plane estimates. Equality of the dimensions alone would not imply it.

## Comparison with the fifteen tuples

The rows below use the **geometric** dimensions, with the first row projection denoted here by $h$, as in the [numerical reduction](../systems/front.md) with $r$ in that role. The right column indicates the point in the formal proof at which the listed tuples have all been disposed of. Some formal exclusions cover more parameters than the corresponding row. The order here makes the correspondence explicit.

| $n$ | $f$ | $e$ | $h$ | number | formal exclusion |
|---:|---:|---:|:---|---:|:---|
| 12 | 2 | 2 | 1, 2 | 2 | `Twv.no_two` |
| 14 | 6 | 4 | 3 | 1 | `Extn.no_fourteen` |
| 13 | 4 | 3 | 2, 3 | 2 | `Extra.no_thirteen` |
| 13 | 5 | 4 | 2, 3, 4 | 3 | `Extra.no_thirteen` |
| 12 | 3 | 3 | 1, 2, 3 | 3 | `Seven.no_three` |
| 12 | 5 | 5 | 3 | 1 | `Quint.Case.impossible` |
| 12 | 4 | 4 | 2, 3, 4 | 3 | `Nine.General.impossible` after the other tensor exclusions |

The Lean proof derives its own disjunction `SmallCases` in `ShortCases`. For instance, at $n=14$ it keeps only $f\ge e+2$, and at $n=13$ it keeps $3\le e\le4,\ f=e+1$ and an equality of test dimensions. It does not take the table as a hypothesis. Size two has already been removed at that point. There the residual quotient has dimension zero. The normalized correction vanishes and the four-dimensional tensor system would require forty **active** labels by `TwvKernel`.

## The extra dimensions

When $n=14$, the physical words have a two-dimensional complement in the simultaneous kernel. On a general second normal $b$, at least two paired inputs survive the additional contraction, since $f-e\ge2$. The proof first separates the two response classes (`ExtnIndependent`). It moves $y$ on the line $y+tb$ while keeping the space in which the equations are compared fixed. The embedding of the varying solutions is `Rank41.Extn.embed_count` in `ExtnProjected`. The lower bound two would persist for all sufficiently small nonzero $t$. The symmetric response equations would then yield infinitely many square roots with distinct linear factors on the fixed space. The finite exceptional sets are removed in `ExtnInfinite`, and `ExtnNoMany` supplies the contradiction using the diagonal relations. This argument uses no numerical specialization to $h=3$.

At $n=13$, split off the one extra word and normalize using the faithful slice from `Minor.faithful`. The exceptional block of labels has one output relation. The argument of `ExtraForced` forces its size to be exactly five. The output span of the remaining labels has dimension fifteen, and the quotient used for the determinant calculation has dimension twelve. The moving normal supplies a polynomial family of degree $d\ge3$. See `ExtraArc`, `ExtraRemaining` and `ExtraEliminate` for these reductions.

For this last block write $m$ for the total allowance for moving four selected rows and $x$ for the cost of a basis in the projected kernel. By `ExtraFindRows` and `ExtraCenterPrice` the chosen rows have total price at most $4d-4+m$, with $m\le4$. Centering the last column gives


$$
x\le26+(4d-4+m)-d=22+3d+m.
$$


The determinant estimate `sharp_bill` in `ExtraExactlyFive` gives one of


$$
12d\le d-1+x,\qquad 12d\le9(d-3)+x.
$$


The second right side is at most $12d-1$. The first requires $8d\le21+m\le25$, hence $d=3$. Now the row selection gives either $m\le2$ or $m\le3$ with no exceptional sets to charge. In the first case $36\le2+x\le35$. In the second the original estimate `bill` gives $36\le x\le34$. This is the last contradiction in `ExtraCenterBill`. The two cases $e=3,4$ use different arguments to obtain the required rows.

## Five paired rows

Here the equality of test dimensions implies that $E$ contains both copies of a two-plane $W_0=\{w:(0,w)\in E\}$. Choose $(u,v)\in E$ with $u\notin W_0$. The returning test calculation produces at least five independent tests supported on individual ratio groups. In `TrioFinish` one first asks whether $v-cu\in W_0$ for some scalar $c$. That branch is eliminated by `QuintProportional`. The alternative uses five distinct groups and the three-dimensional space of pairs of columns annihilating the five constraints. A maximal-rank variation and a two-dimensional eigenvalue argument in `QuintPivot` through `QuintSpectrum` distinguish two groups. The other three supply the deletion argument below.

Let $n_0$ be the number of outside labels, $d_0$ the dimension of the remaining first matrices on the distinguished plane, and $t$ the rank of the control readings on the outside labels, on a block of dimension eight in the reflected formula. These are `otherSet.card`, the dimension of `remaining`, and the rank of `control`. The two complementary restrictions in `TrioBounds` leave exactly the following numerical possibilities for $(d_0,t,n_0)$.


$$
(5,5,23),\quad(4,4,20),\quad(4,5,21),\quad(4,5,22).
$$


For a subset $I$ of the outside labels let $c(I)$ be eight minus the control rank after deleting $I$. The null spaces for $I,J$ intersect in the one for $I\cap J$, and their sum lies in the one for $I\cup J$. Hence


$$
c(I)+c(J)\le c(I\cap J)+c(I\cup J).
$$


An inherited restriction of dimension $c(I)$ has at most $32+d_0+|I|-n_0$ terms. It needs at least sixteen terms for dimension at least four and eighteen for dimension at least five. Conversely if the second readings on $I$ can be interpolated on the chosen column line, pivot deletion gives $n_0+c(I)\ge24+|I|$, strengthened to $26+|I|$ for $d_0=5$. These are the two bounds in `TrioLoss`.

A single live label eliminates the cases $n_0=23,20$. At $n_0=21$ choose two live singletons. Each requires $c\ge4$, while the empty set has $c=3$ and the pair has $c\le4$. At $n_0=22$, `TrioDouble` and the adjacent pair construction give two interpolable pairs having exactly one label in common. Each has $c\ge4$. Their intersection has $c\le3$ and their union $c\le4$. In each instance the displayed inequality fails. This finishes the independent case.

All remaining possibilities satisfy $n=12,\ f=e\in\{3,4\}$. They enter the [normalized construction](system.md).

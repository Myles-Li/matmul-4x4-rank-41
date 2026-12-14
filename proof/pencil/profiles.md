# From 38 active labels to fifteen numerical cases

Use a complex forty-term formula, an eligible pencil spanned by two independent original first reads, and the full column orientation. Such a choice exists and there are exactly 38 active labels by [the active-length theorem](forty.md). The definitions and inequalities refer to [Radial evaluations](radial.md). In particular

$$
u=n-6,\quad c=f-2,\quad \delta=e-r,\quad j=4-\delta .
$$


## 1. Using the opposite orientation

The [two-parameter argument](parameters.md) and [the cubic exclusion](cubic.md) give $n\le15$. Thus there is no column-preserving input pair by [the pair bound](pure.md).

The opposite orientation may have only three-dimensional combined column support. Nevertheless $n'\le15$. Otherwise $f'\le6$ by §2 of the two-parameter argument, which is independent of support. The projective test (6) in the opposite orientation, using the absence of a forward pair, gives $g'\le c'$ since $c'\le4$. Indeed for $\ell'>0$ it gives $\ell'\le c'-1\le3$ and $3g'\le3c'+\ell'-1$. Thus

$$
e'+2\le g'\le f'-2\le4 .
$$

At $e'=1$ this contradicts $f'\le3r'$. At $e'=2$ it forces $f'=6,\ g'=4,\ n'=16$, violating $f'\le2e'$ there. Hence the opposite orientation also has no column-preserving pair.

## 2. The short list

We check $f\le6$ in the full orientation. When $n=12$, [General planes](planes38.md) gives $f\le e$, and when $n=13$, [Moving planes](planes.md) gives $f\le e+1$. Here $e\le6$, with $e=6$ only at $r=4,n=12$, by $u\le4j-\max(0,r-\delta)$. At $14\le n\le15$, this same vertical bound gives $e\le4$ except possibly $r=4,e=5$, ruled out by [Large row graphs §4](graphs.md). Thus $f\le2e-2\le6$ by the pair bound.

Now the projective test in the full orientation gives $g\le f-2$ as before. The paired evaluation inequality yields

$$
e+n-14\le g\le f-2 .
$$

It follows that $f=e$ at $n=12$ and $f=e+1$ at $n=13$. At $14\le n\le15$ we get $e+n-12\le2e-2$, so $e=4,\ n=14,\ f=6$. In all cases $g=f-2$.

Use the [binary determinant bound](test-pairs.md), which applies since $f\le6$. At $n=12$ it excludes $e=6$ and also $e=5,r=4$, since equality $g=j+2(4-r)$ requires $f=6$. At $n=13,\ e=5$, we have $f=6,\ g=4,\ u=7$. The vertical bound gives $r\ge3$. For $r=3$ we have $\delta=2,\ j=2,\ u=4j-(r-\delta)$ and $g=2j$, contradicting [simultaneous saturation in the full orientation](graphs.md) §5. For $r=4$ the binary determinant bound gives $g\le j=3$. This excludes $e=5$, and the pair bound gives $e\ge3$. At $n=14$ the complete block $r=2$ is impossible by [Comparing two radial parameters §1](parameters.md), and $r=4$ would give equality in the binary determinant bound with $j+4-r=4>3$. The remaining ranges of $r$ use $f\le3r,\ u\le4j-\max(0,r-\delta)$.

| $n$ | $f$ | $e$ | $g$ | $r$ | Count |
| --- | --- | --- | --- | --- | --- |
| 12 | 2 | 2 | 0 | 1, 2 | 2 |
| 12 | 3 | 3 | 1 | 1, 2, 3 | 3 |
| 12 | 4 | 4 | 2 | 2, 3, 4 | 3 |
| 12 | 5 | 5 | 3 | 3 | 1 |
| 13 | 4 | 3 | 2 | 2, 3 | 2 |
| 13 | 5 | 4 | 3 | 2, 3, 4 | 3 |
| 14 | 6 | 4 | 4 | 3 | 1 |

This is a necessary list. No row is asserted to be attainable. The [integer check](verify.py) repeats the bounds and the cuts appearing in the proof. The first three rows all have nonzero general-plane determinant by [General planes](planes38.md). The fourth row is excluded in [the five-row argument](../rectangles/profile.md).

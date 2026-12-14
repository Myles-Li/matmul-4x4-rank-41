# Three-dimensional test columns on a rank-one family

Work in the complex length-forty setting, with two independent original first anchors $A,N$ of full combined outer support. Put $L=\langle A,N\rangle^\perp\subset\operatorname{Hom}(K,O)$, and use $a_i,V_i,W_i$ for the first forms, second forms and output coefficients of the forty terms. All three spaces $K,O,J$ have dimension four. The second input lies in $K\otimes J$. We use the [rectangle estimates](../rectangles/rectangle-bounds.md), [the additional estimates](../pencil/rows.md) and the exact-support elimination of [Two words](../core/two-words.md).

Let $\Gamma$ be an irreducible family of rank-one tests $\xi=c\otimes v$ in $O^*\otimes J^*$ for which the $c$'s span exactly a three-space $x^\perp$, $x\ne0$. Take the set $I$ of the 38 active positions where a general test in this family is nonzero on $W_i$. Then

$$
\operatorname{rank}(a_i|_L:i\in I)\ \ge12.           \tag{1}
$$

The row $v$ may be fixed.

## 1. Three first matrices on one outer line

If (1) fails then $N_0=\ker(a_I|_L)$ has dimension at least three. Multiplying by unrestricted second inputs shows that every $M\in N_0$ satisfies $cM=0$ for all tests in the family. Thus $N_0\subset x\otimes K^*$. At least one anchor equation is nonzero on this four-space by full combined outer support, so $\dim N_0=3$. Write $N_0=x\otimes B$ for a three-space $B\subset K^*$.

Let $S$ be the exact support of $N_0$ in the original table and $n=|S|$. All first matrices supported on $S$ belong to $N_0$, since the two anchors and the positions of $I$ are outside it. Define

$$
\mathcal W=\langle W_i:i\in S\rangle,\quad R=\mathcal W^\perp,\quad
 r=\dim R,\qquad
 \mathcal D=\bigcap_{i\in S}\ker V_i,\quad d=\dim\mathcal D.
$$

By multiplication on $N_0$,

$$
\Gamma\subset R\subset x^\perp\otimes J^*,\qquad
             \mathcal D\subset B^\perp\otimes J,
             \quad r\ge3,\quad d\le4.
$$

The following inequalities use $c(U)$ for exact multiplication cost in one slot and $c_j$ for the relevant lower bounds at dimension $j$:

$$
n\ge28-r-d,\qquad
      40-n\ge c(\mathcal D)+9,\qquad
      40-n\ge c(R)+1 .                                              \tag{2}
$$

The first uses the rank-four product at one general member of $N_0$, on which the second rank is $16-d$ and output rank $16-r$. For the second, when multiplying a member of $\mathcal D$, the first corrections killing $B^\perp$ have dimension twelve and joint kernel $N_0$ outside $S$. For the third, when testing against $R$, take first corrections in $x\otimes K^*$, of dimension four with the same kernel.

We can take $3\le r\le5$. Indeed $r\ge6$ is ruled out by the $t=3$ part of [Two words §§2–3](../core/two-words.md) after transposing the first slot and interchanging the second input and test. In that proof the supported first space becomes $B\otimes x$, and the two numbers there called $d,w$ are $r,16-d$, respectively. The inequalities and exclusion in those sections require only the original table, exact support, dimension three in the fixed column block, and $r\ge6$. No variation of planes is needed.

Since $\mathcal D$ lies on a single column, $c(\mathcal D)=4d$. Thus (2) gives $3d\le3+r$, so $d\le2$ and

$$
n\ge26-r .                           \tag{3}
$$


## 2. The unused rows on the other side

Put $P=\operatorname{rows}(R)\subset J^*$, $p=\dim P$. We have

$$
c(R)\ge4(p+2).                       \tag{4}
$$

Indeed take any formula on $R$ and a general test $c\otimes v\in\Gamma$. Its $j$ active positions have a common support over this dense open subset by irreducibility. On that set the first forms have rank at least twelve, since $M\mapsto M^t c$ is recovered for every such $c$ and the $c$'s span three dimensions. If the whole formula has length $l$, the second forms at those positions have rank at least $4p-(l-j)$, since over all positions they recover the action on $P$ by the definition of the total row span. The scalar bilinear form on the two inputs at this rank-one test has rank four. Hence $4\ge12+4p-(l-j)-j$, giving (4).

Set

$$
S^+=\{i:W_i\in\mathcal W\},\qquad n^+=|S^+|,\qquad
  \beta=\operatorname{rank}\big(V_i|_{K\otimes P^\perp}:i\notin S^+\big).
$$

Using a general test in $R$, which detects every label outside $S^+$, we obtain

$$
40-n^+\ge c(R)+\beta+\max(0,1+n-n^+),
       \qquad 40-n\ge c(R)+\beta+1 .                               \tag{5}
$$

In fact the first corrections in $x\otimes K^*$ have rank one off $S$, losing at most $n^+-n$ upon deleting the extra positions. Those corrections and second corrections in $K\otimes P^\perp$ are orthogonal on the remaining labels under the invertible diagonal of the chosen test. They therefore admit disjoint pivot sets, since a vector from one space supported on a pivot set of the other must vanish.

Conversely

$$
n^+\ge c_{4(4-p)-\beta}+4p-r .             \tag{6}
$$

The second inputs in $K\otimes P^\perp$ killed by all second reads outside $S^+$ have dimension $4(4-p)-\beta$. Multiplication on these inputs uses just $S^+$, so the scalar bilinear products span at least their multiplication cost. The projected outputs on $S^+$ modulo $O\otimes P^\perp$ supply $4p-r$ independent relations on these products because their span is $\mathcal W$ of dimension $16-r$, containing $O\otimes P^\perp$.

By (3)–(5), $4(p+2)+\beta\le13+r$, giving $p\le2$. For $p=1$ necessarily $r=3$ and $\beta\le4$. On dimensions 8 through 12 in the four-by-three rectangle the bounds $24,25,28,29,31$ give $c_{12-\beta}+\beta\ge28$. Adding (5) and (6) yields

$$
40\ge12+28+4-3=41 .
$$

For $p=2$ one has $\beta\le r-3\le2$. The bounds $26,24,20$ on dimensions $8,7,6$ in four-by-two give $c_{8-\beta}+\beta\ge22$. Now the same addition gives

$$
40\ge16+22+8-r\ge41 .
$$

This proves (1).

## 3. An extra rank when two test rows are available

Suppose $\Gamma$ contains, at every general $c$ of its column image, all $c\otimes v$ on a plane of rows $V_c$. Then

$$
\operatorname{rank}(a_i|_L:i\in I)\ge13 .          \tag{7}
$$

Indeed by (1) a failure gives $\dim N_0=2$, with $N_0=x\otimes B$ for a two-space $B$. Use the same definitions $S,n,S^+,n^+,R,r,P,p,d,\beta$. Now $d\le8$, with $\mathcal D$ in the two-by-four rectangle. Three independent $c$'s show $r\ge6$. The case $r\ge8$ is excluded as before by transposing and using the $t=2$ calculation of [Two words §§2–3](../core/two-words.md).

In the remaining cases, the counts (2), (4)–(6) become

$$
\begin{split}
    n&\ge28-r-d, \qquad 40-n\ge c(\mathcal D)+6,\\
    40-n&\ge c(R)+2+\beta,\qquad c(R)\ge4(p+2),\\
    n^+&\ge c_{4(4-p)-\beta}+4p-r,\qquad
            40-n^+\ge c(R)+\beta .
\end{split}
$$

Only the correction ranks change. On $\mathcal D$, the first corrections now have eight dimensions, with two in the kernel. On tests in $R$ the first corrections have four dimensions, with two in the kernel off $S$.

If $r=6$, then $p=2$. Indeed, three independent columns with their two-spaces give a direct sum filling $R$. For a general fourth column each coefficient in that basis is nonzero by irreducibility, forcing all three row planes to contain the same two-space. Thus $R$ is a full three-by-two block, of cost at least twenty. Since $c(\mathcal D)-d\le12$, we have $d\le4$, using the bounds $18,20,24,26$ at dimensions five through eight in two-by-four. Hence $n\ge18$, forcing $\beta=0$. But $n^+\ge26+8-6>20$, impossible.

If $r=7$, then $p\ge3$ and $c(R)\ge22$, by the seven-dimensional bound in a three-by-four rectangle. Now $c(\mathcal D)-d\le13$, hence $d\le5$ and $n\ge16$. This forces $\beta=0,\ c(R)=22,\ p=3$. Thus $n^+\ge16+12-7>18$, again impossible. This proves (7).

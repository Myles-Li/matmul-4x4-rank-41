# Support estimates on a three-space

These estimates are used twice in the formal argument. They bound a space of physical second inputs by the number of first directions missed on the opposite set of labels. All supports in the estimates refer to the original forty labels.

## The two complementary supports

Let $q\ne0$, $H=\ker q$ and let $I$ be a set of labels. Use


$$
U=\{a\in O:a_i(a q)=0\ (i\notin I)\},\qquad
 Z=\{B\in H\otimes J:V_i(B)=0\ (i\in I)\}.
$$


Write $t=\dim U,\ h=\dim Z,\ m=|I|$. Assume each label in $I$ reads some $a q$ with $a\in U$ nontrivially. This is the essentiality condition. Deleting any other labels from $I$ preserves $U$ and can only enlarge $Z$.

Let $b$ be the dimension of the span of the output matrices on $I$ after projecting their columns modulo $U$. The bounds needed below are


$$
\begin{aligned}
 t\ge2 &\ \Longrightarrow\quad m\ge 4t+(12-h)+b,\quad h+t\le9,\\
 t=4 &\ \Longrightarrow\quad h\le4,\quad 40-m\le16.
 \end{aligned}
$$


Here are details on their use and provenance. At a general $a q$ with $a\in U$ the active set is exactly $I$. Reading unrestricted second inputs on $I$ gives rank $4+(12-h)$, since their common kernel has $qB=0$ and is exactly $Z$. The output map on $I$ contains $U\otimes J$, so its rank is $4t+b$. The composition has rank four. This proves the first size estimate.

The strict inequality $h+t<10$ is the support theorem `Restriction.essential_small` in `SysRows`. It uses the following subsidiary counts, which also specify the equality cases that the proof has to address.

* Cancelling the first reads on $a q$ outside $I$ removes $4-t$ further terms. This leaves a formula on $Z$ of length $36-m+t$, with output matrices inherited from the original formula. The cancellation is allowed because $(a q)B=0$ for $B\in Z$.
* For $t\ge2$, the rank $12-h$ is at least three and $m\ge11$, by `Cub.Essential.bound`. On a three-space, dimensions $5,6,7,8,9$ of the restricted input require at least $18,20,22,24,25$ terms, respectively. These bounds are proved in `ThreeCosts`, `SysSeven` and `SysEight`.
* If $h+t\ge10$, these inequalities leave $t=2$ or $3$. In the first case the opposite two-space gives $b\ge2$. Now $h=8$ or $9$. Combining $m\ge 20-h+b$ with the cancellation bound gives $b=2$ and $(h,m)=(8,14)$ or $(9,13)$. The second reads vanishing on $I$ have full combined column support in $H$. Thus on the reflected side the complementary first reads have rank at least six on the eight-dimensional block with columns in $U$, by `SysCaps`. This contradicts `Restriction.no_six` in `SysSix`, which excludes a two-space with at least thirteen labels of projected rank at most two and complementary rank at least six.
* In the case $t=3$, $h\ge7$ and the same counts give $m\ge15$. Since the first reads outside $I$ have rank one on the four-space of inputs $a q$, the hyperplane projection estimate gives $40-m\le24$. This estimate and the complementary line bound in `SysCaps` are both needed here. They are the last two inequalities in `essential_small`. In particular $h=7$ would require $m\ge17$. At $m\ge16$ one has $b\ge1$, so $m\ge18$, whereas cancellation gives $m\le17$. The possibility $h=8$ requires $m\ge16$ and $m\le15$. For $h=9$, the cancellation gives $m\le14$.

For $t=4$, we have $h\le5$ and $40-m\le12+h$. If $h=5$, at most seventeen labels remain for a space requiring eighteen. Hence $h\le4$, as claimed.

## A maximal section

Take $y$ with evaluation $B\mapsto yB$ of maximal rank $k$ on $Z$, and put $D=H\cap\ker y$, $\dim D=2$. Write $j=\dim(Z\cap(D\otimes J))$. Then $h=k+j$, $h\le3k$. For any nonzero $x\in H$, evaluating at two covectors cutting $H$ down to $x$ gives


$$
\dim\{w:x\otimes w\in Z\}\ \ge\ h-2k.
$$


We claim $j+t\le6$ for $t\ge2$. Indeed $3j\le2h$ excludes a violation for $t=2,4$. For $t=3$ a violation requires $h=6,\ j=4,\ k=2$. Every nonzero $x\in H$ then carries at least two independent rows. Since $12-h=6$, the first count gives $m\ge18$. For this family of fibers the sharper count `Cub.Essential.price` gives $m\ge13+(12-h)=19$. After cancellation at most twenty terms remain. The inherited-output bound `Horizontal.nineteen` requires at least twenty-one terms for a six-space carrying a nonzero row on every column line. This proves the claim. The code in `HorizontalLimit` uses `Cub.Essential.not_three` at this step.

A slightly stronger variant is needed for the two projections. If $t=3,\ h\ge5$ and every column line in $H$ carries a nonzero row in $Z$, the complementary restriction in `HorizontalThree` gives $m+4(4-b)+9\le40$. Thus $m\le15+4b$, while $m\ge24-h+b$. For $h=5$ the nineteen-term bound and cancellation give $m\le20$. Hence $b\le1$, and neither value is possible. For $h=6$ the twenty-one-term bound gives $m\le18$. This forces $b=0$, again impossible. Larger dimensions were already excluded.

## Why the full opposite space is impossible

Suppose $t=4,\ j\ge2$ and the columns of $Z$ span a space containing $D$. The latter space must be all of $H$. Otherwise all its columns are in $D$, so $k=0$ and $h=0$. The at most sixteen labels outside $I$ suffice for multiplication on $Z$.

Some nonzero $x\in H$ must carry no nonzero row. To see this, suppose every column line carries a row. At a regular rank-one second input the output rank plus $4\dim H$ is at most the length plus four. Thus the output rank is at most eight. Let $J_0$ be the space of rows $w$ such that $O\otimes w$ is contained in the output span. Its dimension is at most one. The count uses the inherited projection bound in `Horizontal.short`.

If $\dim J_0=2$, the output rank is eight and the regular point estimate forces at least sixteen labels. Project their outputs modulo $J_0$ in the row slot. The projection is zero, whereas the two-space estimate `Cub.projection_bound` requires positive rank at eleven or more labels. Thus all the fibers contain the same fixed row $w\ne0$. Only the retained labels read $H\otimes w$. Cyclically permuting slots and applying the strict inequality $h+t<10$ with at least three directions now requires projected output rank at least five modulo $w$. Adding $O\otimes w$ requires at least nine output dimensions, a contradiction.

For a missing fiber we have $h\le2k$. Together with $j\ge2,\ h\le4$ this gives $h=4,\ k=2$. Choose covectors $c,d$ cutting $H$ down to the missing line. Their evaluations together are injective on $Z$, so both have maximal rank two. The map $B\mapsto dB$ on the kernel of $B\mapsto cB$ is an isomorphism onto $dZ$. At a maximal evaluation, every row of every matrix in its kernel lies in its image, by the first variation argument of the [cyclic construction](section.md). Therefore $dZ=cZ$. The two kernels sum to $Z$, whose rows consequently all lie in a single plane.

Transpose the second inputs and permute the other two slots accordingly. The new restricted space has dimension four in a two-by-three block, with row span of dimension three. Every column line in the two-plane has a nonzero fiber by $4+3>6$. Output rank is at least twelve. At a regular rank-one input $x\otimes w$, let $R$ send a first matrix to its vector of products with this fixed input on the retained labels. Its kernel kills the entire column plane by the tangent argument. Hence its rank is at least eight. The composition with the output map has rank four. With at most sixteen labels all inequalities are equalities. In particular the kernel of the output map lies in $\operatorname{im}R$, and $\ker R$ consists of all first matrices killing the column plane.

For such a first matrix and any restricted second input the vector of products lies in the output kernel. It is supported off the support of $\operatorname{im}R$ since the first reads vanish wherever the chosen rank-one input has a nonzero read. Thus it is zero. Every label used on the restricted space now has first read supported on the column plane. The plane cap allows at most eight such labels, too few for the twelve output dimensions. This is the contradiction in `HorizontalTight`, `HorizontalActive`, `HorizontalFlip` and `HorizontalFullKernel`.

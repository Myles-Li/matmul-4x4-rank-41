# Words without the symmetric correction

Use an eligible pencil spanned by two original first reads of a complex forty-term formula. In the notation of [the simultaneous system](../core/universal-system.md), $K,O,J$ have dimension four and $M\in L=S^\perp$ acts on $K\otimes J$. The active length is 38. Assume $S\subset O^*\otimes K$ has full combined $O^*$-support. We use [the physical row inequality and its cost table](../pencil/rows.md) and [the rectangular appendix](../rectangles/rectangle-bounds.md).

## 1. A single column

Suppose $k\in K,\ u\in\mathbb C^{38}$ and the linear map $r:L\to J$ are nonzero and

$$
\begin{split}
         D_Mu&=V(k\otimes r(M))\quad(M\in L_k),\\
         \tfrac12 W D_M^2u&=(Mk)\otimes r(M)\quad(M\in L),
 \end{split}                                                       \tag{1}
$$

where $L_k=\{M\in L:Mk=0\}$. We derive a contradiction.

Let $I=\operatorname{supp}u,\ x=Mk,\ g=\operatorname{rank}(r|_{L_k})$. The vector $x$ ranges over $O$. The first identity implies that the active first reads $a_i$ in $I$ have joint rank $g$ on $L_k$. Every active second read detecting $k\otimes r(L_k)$ is in $I$. The physical row inequality gives $g\le1$. The active second reads outside $I$ have rank at least three on $k\otimes J$, since otherwise at least two rows there are seen only by $I$, again impossible.

Restrict to the joint first kernel on $L_k$, of dimension $10-g$, and use $k\otimes J$ to cancel three outside second reads. The cost table gives

$$
g=0\ \Longrightarrow\ |I|\le 38-3-28=7,\qquad
           g=1\ \Longrightarrow\ |I|\le 38-3-25=10.                \tag{2}
$$

At most six original coefficients have a prescribed support line, and six outputs in $O\otimes h$ force a nonzero physical input $k'\otimes h$ killed by all other second reads. Indeed take the transposed output test as first matrix and the transposed second matrix as second factor. For a set of $j$ outputs on this line let $b$ be the rank of the outside second reads on $K\otimes h$. The inner one-plus-three substitution gives $40-j\ge31+b$. Seven labels would leave at least two free rows needing eight terms among the seven. With six labels at least one such input remains.

If $g=0$, then $r(M)=\Gamma(x)$, and the $a_i,\ i\in I$, depend only on $x$. Take a nonzero scalar component $\gamma$ of $\Gamma$. By (1) their squares span all four quadrics $x_j\gamma(x)$. The reads must span the four linear variables, since the only direction whose derivatives on these four quadrics vanish identically is zero. On $\gamma=0$ the squares thus give at least three more dimensions. If two components of $\Gamma$ were independent, their products with all linear variables have dimension seven and restriction to their common kernel contributes another two. Hence (2) forces $\Gamma$ to have one-dimensional image and all seven supported squares to be independent. By (1) their seven outputs have one row line, contrary to the cap.

Now $g=1$. Write $r(L_k)=\langle h\rangle$ and take a scalar component $t$ of $r$ given by a functional taking value one at $h$. All $a_i,\ i\in I$, are linear forms in the five independent variables $(x,t)$. Their squares span the four quadrics $x_j t$, so the reads span all five variables by the derivative test. A nonzero component $\gamma(x)$ of $r(M)-t h$ would yield another four independent quadrics $x_j\gamma(x)$, and the common zero space of $t,\gamma(x)$ would yield three additional independent square restrictions. This exceeds ten. Thus $r(M)=th$. On $t=0$ the squares give at least four dimensions in addition to the $x_j t$, for a total of at least eight.

Let $d$ be the rank of the outputs in $I$ modulo $O\otimes h$. Each such projected direction supplies a relation on the supported squares by (1), so $1\le d\le|I|-8\le2$ using the line cap. The outside active second reads have rank at least three on $K\otimes h$. Otherwise they would kill $v\otimes h$ for some $v$ independent of $k$. On $L_k$ this product has rank at least two, since two anchor equations can lower the unrestricted rank four by at most two. Only $I$ could supply it, of first rank one there.

For $d=1$, use output tests killing $O\otimes h$ and the one extra direction. This gives an eleven-dimensional test space in a four-by-three rectangle. Only the $40-|I|$ outside original labels contribute. Use $K\otimes h$ to cancel three of those, leaving at most $40-9-3=28$, contrary to the cost 29.

## 2. The ten-label equality

We must have $d=2,\ |I|=10$, with the squares spanning exactly eight dimensions. Their restriction to $t=0$ has dimension four, so the kernel of this restriction is exactly the span of the $x_j t$. In particular no supported read is proportional to $t$. Choose coordinates on $O$ so four independent restrictions become the $x_j$. Every other restriction is proportional to one of them, since its square has no cross terms. Up to scaling each supported read on $L$ has the form

$$
x_j+\beta t .
$$

For each $j$ there are exactly two distinct $\beta$'s. Three would put $t^2$ in the square span by interpolation. One could not produce $x_j t$ without a square term $x_j^2$. Thus there are eight distinct classes with independent squares.

Projecting (1) modulo $O\otimes h$ shows that every singleton class has output on this line. There are at least six singleton classes, hence exactly six by the cap. The other two classes each contain two labels. By the equality consequence of the cap in §1, all labels outside those six singletons have second reads killing $k'\otimes h$ for some $k'\ne0$. Necessarily $k'$ is proportional to $k$, by the same rank test on $L_k$. Thus both repeated classes have $\beta=0$ by the first identity in (1).

Choose a coordinate $x_j$ of a repeated class. Its other class is a singleton with $\beta\ne0$. For every singleton on any coordinate $x_l$, comparison of the $x_l^2$ and $x_l t$ coefficients in (1) puts the output in $\langle e_l\otimes h\rangle$, where the $e_l$ are dual to the coordinate forms. Indeed the sums of weighted outputs in the two classes add to zero, and the difference of their two $\beta$'s is nonzero. The coefficient of $t^2$ in direction $e_j\otimes h$ therefore has exactly one nonzero contribution, impossible in (1). This finishes the one-column obstruction.

## 3. A bound with up to three common rows

Let $E$ be a space of dimension $m\le3$, and let $\mathcal C\subset\operatorname{Hom}(E,K)$. Suppose $R:L\to E\otimes J$ is linear with total coefficient space $E$, meaning that contractions on $J$ of all $R(M)$ span $E$. Suppose every $C\in\mathcal C$ has a word $u(C)$ satisfying

$$
\begin{split}
    D_Mu(C)&=V(CR(M))\quad(MC=0,\ M\in L),\\
    \tfrac12 W D_M^2u(C)&=MC R(M)\quad(M\in L).
 \end{split}                                                      \tag{3}
$$

Then

$$
\dim\mathcal C\le
                    \begin{cases}0&m\le1,\\3&m=2,\\5&m=3.\end{cases} \tag{4}
$$

Indeed $\mathcal C$ contains no nonzero rank-one matrix by §§1–2. In that case the row $r$ is nonzero by total coefficient space, and $u(C)\ne0$ by the second identity. This proves the result for $m\le1$. For $m=2$, a four-space would meet the rank-one locus by projective dimension in the four-by-two rectangle.

Suppose now $m=3$ and pass to a six-space $\mathcal C$. First $q=\operatorname{rank}R\ge6$. Otherwise $\ker R$ has dimension at least nine, so each rank-two $C$ admits a nonzero $M\in\ker R$ with $MC=0$. On $\ker R$ this is equivalent to $D_Mu(C)=0$. The forward implication is in (3), and the reverse follows from polarization against an arbitrary $N\in L$, using total coefficient space. Thus these nonzero kernels depend only on the finitely many word supports. The planes $\operatorname{im}C$ would lie in a finite union of fixed proper subspaces. But for a general $Y=\ker y$, at least three independent $C$'s map into $Y$. On any three-space of these, the determinant of $C\mapsto bC$ for $b\in Y^*$ vanishes on at least a curve. Each nonzero kernel member has rank two and image $\ker(b|_Y)$, yielding infinitely many planes. A general $Y$ intersects each of the fixed proper subspaces in at most a plane.

For $b\in J^*$ define $T_b:E^*\to L^*$ by $T_b(\lambda)(M)=\lambda(R(M)b)$. Their common kernel is zero and their images span dimension $q\ge6$. The general $T_b$ has rank three. Indeed, if the maximum rank were at most one, the rank-one sum test would give a common image line or a common kernel hyperplane. At maximum rank two put $T_{b_0}$ in identity two-block form. Expanding three-minors of $T_{b_0}+tT_b$ gives

$$
T_b=\begin{pmatrix}A_b&Z_b\\ B_b&0\end{pmatrix},
                       \qquad B_b Z_b=0 ,
$$

where $Z_b$ has one column. It cannot vanish identically by the common kernel condition. If its span is a line, the $B_b$ all kill that line, so the remaining column of $B_b$ is linear in $b$ and vanishes at $b_0$. All images then span at most $2+3=5$ dimensions. If $Z_b$ spans the two-space, polarization gives $B_b Z_c=-B_c Z_b$. Thus $B_b=0$ when $Z_b=0$, and all values $B_b Z_c$ factor through the alternating square of the two-space. The lower target sees at most one dimension, again impossible.

For $e\in E$ write $C_e:\mathcal C\to K,\ C\mapsto Ce$, and define

$$
D(A)=\dim\sum_{e\in A}L C_e\quad(A\subset E)
$$

inside $\operatorname{Hom}(\mathcal C,O)$. In dimensions $1,2,3$ the lower bounds are $10,20,24$ respectively.

* For $e\ne0$, $\ker C_e$ is a space of four-by-two matrices avoiding rank one, hence has dimension at most three. Thus $C_e$ has rank at least three and at most four first dimensions kill it.
* An annihilating dual array $X\in O^*\otimes\mathcal C$ must have $(1\otimes C_e)X\in S$ for each $e\in A$. For two independent $e$'s these tensors determine $X$, since a member of $\mathcal C$ killing a plane is zero. This leaves dimension at most four.
* For $A=E$, the map $e\mapsto(1\otimes C_e)X$ either has a kernel plane, giving $X=0$, or fills $S$. The latter makes $X$ have rank four by full $O^*$-support. A nonzero $e$ in the kernel then puts four independent elements in $\ker C_e$, impossible.

## 4. Comparing two contractions

Take general $b,c\in J^*$, write $H_b=\operatorname{im}T_b,\ H_c=\operatorname{im}T_c$, and let $s=\dim(H_b+H_c)$. The map $M\mapsto R(M)b$ is onto $E$. Before multiplication of linear factors the scalar tests of

$$
M C R(N)b
$$

as a function of $C$ with values in $O$ give a space in $L^*\otimes H_b$ of dimension $D(E)=24$. Indeed the kernel of these tests annihilates precisely the coefficient space $\sum_{e\in E}L C_e$. Restricting $N$ to $\operatorname{ann}H_c$, the resulting dimension is $D(A)$ for $A=\{R(N)b:N\in\operatorname{ann}H_c\}$, of dimension $s-3$. All tuples from $c$ vanish on this restriction. Thus before multiplication the two sets span at least $24+D(A)$ dimensions.

Putting $M=N$ loses at most $\binom{s}{2}$ dimensions, the kernel on $L^*\otimes(H_b+H_c)$. These quadrics are in the span of the 38 first squares by (3). They vanish on the common kernel of $H_b+H_c$, on which the first reads separate points by multiplication. Independent square restrictions give

$$
38\ge24+D(A)-\binom{s}{2}+14-s .
$$

At $s=5,6$ the right side is at least 43 and 41, respectively. The value $s=3$ contradicts total span at least six. Hence $s=4$.

Put $U=H_b\cap H_c$ of dimension two. Every general $H_d$ either lies in $H_b+H_c$ or contains $U$, by comparing its two intersections with $H_b,H_c$. Each intersection has dimension at least two. Distinct ones span $H_d$, and equal ones give $U$. By irreducibility and the total span the latter containment holds generally. Modulo $U$ the maps $T_d$ therefore have rank at most one. Their images span dimension at least four, so they have a common kernel hyperplane in $E^*$, annihilating a line $\langle e\rangle\subset E$. The induced maps from the one-dimensional quotient depend linearly on $d$, so $q=6$. Projection of $R$ to $(E/\langle e\rangle)\otimes J$ uses only variables in $U$, so its rank is at most two. Hence $\operatorname{im}R$ contains $e\otimes J$, and $L'=R^{-1}(e\otimes J)$ has dimension twelve.

Let $j=\dim\ker(M\mapsto MC_e)\le4$ on $L$. On $L'$ the right side of (3) supplies all products of four independent row variables with at least $12-j$ independent variables from $MC_e$. These span at least $4(12-j)-6$ quadrics, since multiplication loses only the alternating square of the common variables. The eight-space $\ker R$ adds eight independent square restrictions. Finally use tuple tests for a general $b$ annihilating $L C_e$. They have dimension $24-(14-j)=10+j$, since the original tuples have dimension 24. Their second factors are in the two-space annihilating $L'$, so at most one dimension is lost on multiplication. They vanish on $L'$, giving

$$
38\ \ge\ 4(12-j)-6+8+(9+j)=59-3j\ \ge\ 47 .
$$

This proves (4).

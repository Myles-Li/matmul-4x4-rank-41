# Proportional rows

We use the [main proof](profile.md) and its numbering. Suppose $h'=\mu h\bmod H_0$ in (6), and write $\langle v\rangle=J\cap h^\perp$.

## 1. The distinguished group

For every $C\in G$, $(C'-\mu C)h=0$. Thus $C'-\mu C\in O^*\otimes v$, so the kernel has dimension at least two. This kernel consists precisely of the tests supported on the group with diagonal value $\mu$. Denote it by $G_\mu$. By §5 it has dimension two. Each single-group test of a different value lies in $O^*\otimes v$, so each other group supports at most one independent test by §5.1. Since $d\ge5$, at least three such other groups exist. Their physical test spaces are fixed on the open set of constant partition, so the line of $v$, obtained from any one of them, is fixed too.

The map $C\mapsto Ch$ is injective on $G_\mu$. If $d=5$, its image on $G$ has dimension three by §6. The three other single-group tests give three independent kernel vectors, exhausting that kernel. If $d=6$, the other four single-group tests span $O^*\otimes v$, which meets $G_\mu$ trivially. This also proves the claim.

Consequently $G_\mu$ has total column space a plane $D$. In coordinates of $J$ with first evaluation on $h$, it consists of matrices with columns $(u,Q u)$ for $u\in D$ and a linear endomorphism $Q$ of $D$. This endomorphism is nonscalar by §5.1. The total row space is therefore the whole $J$, so $J$ and $H_0$ are fixed as the flag varies.

The joint product on $L$ tested by $G_\mu$ requires eight independent second forms. Indeed, suppose $C B^t\in S$ for every $C\in G_\mu$. For an eigenvector of $Q$, the corresponding $C$ has rank one. Hence $CB^t=0$ as $S$ has no nonzero rank-one member. This puts one line of $J$ in $\ker B$. Now every $CB^t$ has rank at most one, so all vanish. Thus $BJ=0$, which also suffices. This common kernel has codimension eight in the space of second inputs.

By the eight-label bound of §5 for a group with total column plane $D$, the group consists of exactly eight labels, all participating. Their second forms span $K^*\otimes J$. Their first forms on $L$ have rank exactly seven. By §5 all lie in $D\otimes K$ modulo $S$, whose image has dimension seven, and the total column plane of the tests forces all of that image to be read.

For the other $d-2$ groups let $I_g$ denote the support of the corresponding test $u_g\otimes v$, taking just the participating labels. Put

$$
\ell_g=\operatorname{rank} V_{I_g}|_{\{B:Bv=0\}},\qquad
       b_g=\operatorname{rank} V_{I_g}|_{K\otimes H_0}.
$$

Then

$$
|I_g|\ge4+\ell_g,\qquad \ell_g\ge b_g\ge2.    \tag{10}
$$

Indeed, the four first directions $u_g\otimes K$ remain independent modulo $S$, and the second readings on $Bv=0$ weighted by the nonzero test coefficients give $\ell_g$ independent first-form relations. If $b_g\le1$, these labels together with the eight distinguished ones would give at least twelve original second forms of projected rank at most one modulo $K^*\otimes J$, contrary to the [ten-label bound](rectangle-bounds.md) §5.

## 2. Six dimensions of single-group tests

If $d=6$, let $U_v=V(\{B:Bv=0\})$, of dimension twelve. The domain of $T$ returning this space to itself has dimension at most $f=5$. Thus $\dim(U_v+TU_v)\ge19$. But on the distinguished group the projection of this sum has dimension at most four, since the second forms there span $K^*\otimes J$. On each of the four other $I_g$ the projection has dimension $\ell_g$ because $T$ acts by a scalar there. Using (10) and allowing every remaining coordinate to contribute one dimension gives

$$
19\le\dim(U_v+TU_v)\le38-(8-4)-4\cdot4=18 .
$$

This rules out $d=6$.

## 3. Five dimensions of single-group tests

Suppose $d=5$. Use (8), valid since $d<6$. Put $I=\operatorname{supp}w(G)$ and $j=38-|I|$. For the three nondistinguished groups put

$$
I_*=\bigcup_g I_g,\qquad U=V(K\otimes H_0),\qquad
                 U_*=U\cap\mathbb C^{I_*},\qquad
                 k=\dim U_*,\qquad b=\sum_g b_g .
$$

The spaces $U,U_*$ are fixed because $J$ and all three supports are fixed.

We have $2k\le b$. Indeed, on these three groups only, choose a projectivity sending their three distinct values to three fixed distinct finite nonzero values. Write it as $t\mapsto(c_1+d_1 t)/(a_1+b_1 t)$. If a nonzero pair $(s,Ts)$ in $U_*^2$ exists, the pair

$$
(a_1 s+b_1 Ts,\ c_1 s+d_1 Ts)
$$

gives a nonzero pair in $U_*^2$ at those fixed values. Denote such a pair by $(V(B),V(B'))$. It can now be kept fixed for all general flags. At each flag choose the projectivity anew, using
$x'=a_1 x+b_1p,\ p'=c_1 x+d_1p$. We get

$$
a(x'y^t)*V(B')=a(p'y^t)*V(B).
$$

Both sides vanish outside $I_*$, so no nonvanishing condition there is needed. By (1), $x'y^t B'=p'y^t B$. As $x',p'$ are independent, varying $y$ forces $B=B'=0$, a contradiction. Thus $U_*\cap T U_*=0$. Its sum with $T U_*$ projects into spaces of dimensions $b_g$ on the three groups, proving the inequality.

Inside $\ker\Phi|_{\mathbb C^I}$, the distinguished group contributes one dimension, since the first forms there have rank seven. Each $I_g$ contributes at least $b_g$, by weighting $U$ with its test. For general $C\in G$ the support of $w(C)$ is exactly $I$, and $w(C)*U$ is also in this kernel since both tests $C,C'$ have rows in $J$. Its projection away from the four sets already counted has rank at least $8-k-j$. Indeed $U$ is zero on the distinguished group and loses $k$ dimensions when deleting $I_*$, then at most $j$ on the missing labels.

Together with (8) this gives

$$
38-j\ge26+1+b+8-k-j,\qquad b-k\le3.
$$

Since $2k\le b$ and $b\ge6$, equality holds with $b=6,k=3$. In particular $j>0$, since otherwise (8) gives rank at least 27. The equality $2k=b$ implies

$$
U_*+TU_*=\bigoplus_g U|_{I_g},
$$

where each projection is extended by zero to all coordinates. Also, projecting $U$ away from $I_*$ and then deleting the missing labels loses the full $j$ dimensions at the second deletion. For each missing $i$ there is therefore a vector of $U$ equal to $\mathbf e_i$ outside $I_*$. Its projection to $I_*$, extended by zero, belongs to $U_*+TU_*$. Subtraction gives $\mathbf e_i\in U+TU$, impossible by (9). This finishes the proportional case.

# The rank-two relation on a Schubert component

In the setting of [the Schubert reduction](schubert5.md) assume at least one rank-two relation on the supported squares at a general plane. Then the intrinsic word on the line of planes through a general inner point has degree

$$
\boxed{b\le2}.
$$

In particular this statement allows noninjective physical lifts at exceptional points of that line.

## 1. The two supports and a common kernel

Argue by contradiction, assuming $b\ge3$. Use the same $K_0$, general $Y=\ker y$ containing $K_0$, general $k\in Y$ and $D=\langle t,k\rangle$ with general $t\in K_0$. Let $I$ be the generic support of the intrinsic word and let $m=38-|I|$. Write $H_D:X_D\to D\otimes J$ for its injective physical lift at the general point.

As in [the square-divisor calculation](square-divisor.md), a rank-two relation factors as $M_1\odot M_2$ for two independent radial matrices $M_j=x_j y\in L$. Set $S_j=\operatorname{supp}a(M_j)$ on all active labels, $I_j=I\cap S_j$. We take the finite choices of supports fixed on a dominating family. The $I_j$'s are disjoint, so

$$
l=|S_1\cap S_2|\le m .
$$

For fixed general $y,k$, each $M_j$ may be held fixed as $t$ varies. We have $H_D(M_j)=t\otimes u_j(t)$ and its active second reads have support exactly $I_j$. All hypotheses of [the twelve-output lemma](radial12.md) apply. With its notation

$$
w_j=\operatorname{rank}W_{S_j}\ge12,\qquad
              n_j=|S_j|\ge w_j+6.                               \tag{1}
$$


The span of all the rows of $WD_{M_j}$, as the $j$-th member varies, has dimension at least $w_j+4$. One member has rank $w_j$. For a second with independent normal $y'$, the physical words $V(B)$ with $yB=0$ give another four independent dimensions, by $x_j' y' B$. The two row spans for $j=1,2$ intersect in at most $l$ dimensions by their supports.

On the other hand their common kernel contains $V(K_0\otimes J)$ of dimension eight. It contains at least one more dimension by [the Schubert reduction](schubert5.md), §§3–4. Indeed choose any nonzero $z\in K_0\cap\ker e$ in that notation. There $R_{(z,0)}(M_j)=0$ for every general member of both families. The simultaneous identity for $F$, with $M_jz=0$, shows that $F(a,(z,0))$ belongs to this kernel for every $a$. Some such word is outside $V$, as $(z,0)\ne0$ is an element of $\mathcal S\subset\operatorname{Hom}(O,\mathbb C^{38}/V)$. We have proved

$$
w_1+w_2\le21+l .                   \tag{2}
$$


## 2. At most four missing labels

By the [square-divisor calculation](square-divisor.md) every supported-square relation is in $\operatorname{Sym}^2P_y$, where $P_y$ is the radial matrix space with normal $y$. It has dimension at most three for general $y$ in this pencil, because a rank-at-least-three anchor has kernel of dimension at most one. The supported first restrictions separate $P_y$ by injectivity of $H_D$, so their squares have rank at least $\dim P_y$ there. Thus the relation dimension $r$ is at most three.

The output identity $WD_M^2\lambda=0$ on $X_D$, polarized, shows that its $21-r$ independent supported squares lie in the kernel of $W_I\operatorname{diag}(\lambda|_I)$. Consequently

$$
|I|\ge 21-r+\operatorname{rank}W_I.       \tag{3}
$$


If $H_D$ has total row space $J$, then $W_I$ has rank sixteen by the mixed output formula $WD_ND_M\lambda=N H_D(M)$, since $N\in L$ may be prescribed on the general $D$. This last fact follows by using a normal of $D$ where the two anchor values are independent. In this case $m\le4$.

Otherwise $H_D(X_D)=D\otimes J_D$ for a three-space $J_D$, by dimension. We only need consider $m\ge3$. For all $i\notin I$, write the second read at $u\otimes h$ as $V_i(u)(h)$, with $V_i(u)\in J^*$. The vectors $V_i(k)$ for a general $k$ are all proportional, since they annihilate $J_D$. Thus either all the maps $V_i$ are proportional or they take values on a fixed line $\mathbb Cv$. This follows by applying the rank-one matrix space observation to the linear space of matrices with those columns, as $k$ varies. In the proportional case the common map cannot have rank at least two, by the [multiplicity bound](../pencil/planes38.md), §1. This bound also follows by including that repeated matrix and a general auxiliary matrix in an eligible pencil and applying [the active length theorem](../pencil/forty.md), §2. Hence in all cases under consideration

$$
V_i(B)=q_i Bv\quad(i\notin I),\qquad J_D=\ker v,
                              \qquad m\le6,                      \tag{4}
$$

by the [six-label bound](../pencil/planes38.md), §1.

Here $W_I$ contains $O\otimes\ker v$ in its image. Its rank is at least fifteen. Otherwise two independent tests $c_1\otimes v,c_2\otimes v$ would be computed on $L$ by the at most six missing terms alone. But $(c_1 M,c_2 M)$ has joint rank at least $8-1=7$ as $M$ ranges over $L$. Indeed, at most one independent anchor is supported on $\langle c_1,c_2\rangle$ since the pencil contains a member of rank at least three. All these first coordinates are required by varying $Bv$. Thus (3) gives $|I|\ge21-3+15=33$, or $m\le5$.

If $m=5$, (3) forces $r=3$. Then $\dim P_y=3$ and its supported first restrictions span precisely three directions. Indeed their squares have rank three there, so in a basis of three such restrictions every other square is diagonal. Let $M_1',M_2',M_3'$ be the radial matrices dual to this basis. Every pair gives a rank-two deficient-square relation. The three supports on $I$ are disjoint and each has at least $18-5=13$ members by (1), exceeding the available 33. The supports can again be fixed on a dominating family, since the choices of basis positions are finite. Thus $m\le4$. Moreover $m=4$ in the four-row case would also force $r=3$ and is excluded by the same argument.

By (1) and (2), some $w_j=12$. We turn to this equality.


## 3. The equality $w_j=12$

Fix that factor and omit the subscript $j$. Reuse $S,S^+,n,n^+,\mathcal W,Z,O_0,J_0,o,h,E,d,k_E,X',p,q$ from [the twelve-output lemma](radial12.md), §1. All complementary counts are in the original 40 labels. We show

$$
n\ge21,\qquad o=h=1.                  \tag{5}
$$


We have $n\ge18$. The four-dimensional $Z\subset O_0^\perp\otimes J_0^\perp$ costs at least sixteen. Indeed a complete corner requires at least 24 supporting labels, more than the $40-n^+\le22$ available. The two-by-three case is in [the corner-support bounds](../planes/corner-support.md), §1. If both supports of $Z$ have dimension three, project off a general output line. If dimension drops, $Z$ contains a rank-one element with any general output direction, so the general-direction rank inequality gives $4(3+3-1)=20$. Otherwise the image still has full support three on the other side. In fact loss there would give $Z u$ equal to the projected-away line for some $u\ne0$. The locus of $[u]$ with $\dim Zu\le1$ has dimension at most one, since otherwise the rank-one matrix space of evaluations would force either a common image line or a one-dimensional $Z$. Its image lines cannot cover the plane. Thus the dimension-preserving projection leaves a four-space with full two-by-three support. Consequently

$$
n^++p+q\le24,\qquad o,h\le2 .
$$

The second assertion uses $4o+4h-oh\le12$. If $n^+<24$ then $p,q\ge1$ by the twelve-output lemma. If $o=2$ or $h=2$, equality $n^+=24$ is impossible by the eight-label plane cap on the sixteen outside terms, since both correction ranks would be zero. In that case at least seventeen terms remain outside $S^+$, so the correction rank on the two-dimensional side is at least three by the sixteen-label projection cap and $n^+\le20$.

If $n=18,19,20$, then $d\ge6,5,4$, respectively. At $k_E=1$ inequality (4) of the twelve-output lemma requires $40-n\ge16+6$, but here $d=4$ and $n\ge20$. At $k_E=2$ the same inequality gives

$$
40-n\ge r(E)+8-\dim X',\qquad
                      \dim X'\le 2o\le4 .
$$

The respective costs of $E$ are at least 20, 18, 16, using the original corner support bound for dimension four. Only $n=20$ with $o=2,\dim X'=4$ could remain. Then $X'$ is the complete corner of maps $K/K_0\to O_0$, supported on twenty positions, impossible. This proves (5).

If the other output rank is also twelve, (5) applied twice gives $l\ge42-38=4$. If the other output rank is larger, (2) gives $l\ge4$. Thus in every case $l=m=4$, and §2 gives (4) for all four common labels.

## 4. The two cross products cannot use one common label

For definiteness take $j=1$ in (5), $O_0=\langle x\rangle,\ J_0=\langle h_1\rangle$. Thus the radial inputs of the first family have the fixed outer direction $x$. Their supported physical lifts on varying $t$ have row direction $h_1$. In particular $h_1\in\ker v$, by (4) and its proof.

If $n^+=24$, then $p=q=0$, so the entire four-space $K\otimes h_1$ of physical inputs is supported on $S^+$. But its reads on all four common labels are zero by (4). A support of size at most twenty is impossible for this four-space. To see this take the exact support $G$ at a general member. The first reads on $G$ must separate all sixteen first coordinates. The product at that member has rank four, hence $w_G=\operatorname{rank}W_G\le |G|-12$. The complementary $16-w_G\ge8$ output tests kill $O\otimes h_1$, so are in a four-by-three rectangle. They have cost at least $24+8-w_G$ by substitution down to dimension eight. This exceeds $40-|G|$. Therefore $n^+\le22$, and $p,q\ge1$.

If $n=n^+$, the space in $K\otimes h_1$ supported on $S$ has dimension at most two. Indeed the second radial family kills it, since the only common support consists of labels on which its second reads vanish by (4). As the normals vary the columns must lie in $K_0$. Thus $q\ge2$. When $n=22$ this contradicts $n+p+q\le24$. When $n=21$ we also have $p\ge2$. In fact $d\ge3$ by (2) of the twelve-output lemma. If $k_E=1$ its inequality (4) gives $40-n\ge12+9$. If $k_E=2$, then $X'$ kills $K_0$, and $p\ge2$ follows from $o=1$ and $S=S^+$. This too is impossible.

The only remaining option is $n=21,\ n^+=22,\ p=q=1$. Write $i_*$ for the one label of $S^+\setminus S$. By $q=1$, a three-space of $K\otimes h_1$ is supported on $S^+$, so choose $k'\otimes h_1$ in it with $k'\notin K_0$. Its product with a general $M_2=x_2 y$ is nonzero. All common labels of $S$ and $S_2$ still vanish on this physical input. Therefore $i_*$ is an active label in $S_2$, and $W_{i_*}$ is a multiple of $x_2\otimes h_1$.

By $p=1$, three dimensions in $x\otimes K^*$ are supported on $S^+$. Choose $x\otimes f$ in them with $f|_{K_0}\ne0$. Multiply by $t\otimes u_2(t)$ for a general $t$, using the lift of the second radial factor. This physical input is supported on $I_2$ among the active labels and is allowed to be nonzero on anchors. Its active reads on $S$ are all zero since $I_2\cap S=\varnothing$, and $S^+$ contains no anchor since $i_*$ is active. The nonzero product therefore uses only the same label $i_*$. This puts $W_{i_*}$ in $x\otimes J$, impossible because $x,x_2$ are independent. This proves the degree bound.

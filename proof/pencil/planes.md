# Two independent multipliers on a moving plane

Use the [radial setup](radial.md) in either orientation. We prove

$$
n\le13\ \Longrightarrow\ f\le e+1 .    \tag{9}
$$

In particular this bound applies whether $m=38$ or $m\le37$.

## 1. Six-dimensional images in a common nine-space

Assume $n\le13,\ f\ge e+2$. By the [column test](pure.md), every nonzero pair $B,B_p$ spans at least two column directions. Take a general plane $D_0$ in $Y$, defined there by $b^t=0$. It is a general plane in $K$ as the flag varies. Put

$$
\mathcal M=\{M\in L:MD_0=0\},\qquad
   C_y=\{D^{-1}V(B): B\in F,\ \operatorname{im} B+
                                     \operatorname{im} B_p\subset D_0\}.
$$

The notation suppresses the plane. Restriction to $Y$ maps $\mathcal M$ onto all $a b^t,\ a\in O$, with kernel $\langle X,X_p\rangle$, so $\dim\mathcal M=6$. The additional equation $b^t[B\mid B_p]=0$ takes its values in $E$, hence $\dim C_y\ge2$.

For each nonzero $u\in C_y$, $M\mapsto D_M u$ embeds $\mathcal M$ into $\mathcal N$. Membership follows by the two radial evaluations. For injectivity, the total column support of the physical second matrices whose evaluations are supported in $\operatorname{supp}u$ contains $D_0$, by the two matrices $B,B_p$. This support belongs to a finite list of fixed spaces, so must be all of $K$ for general $D_0$. A matrix with $D_M u=0$ would kill all those columns.

At $n=13$ choose $k$ generating $\mathcal N/V(Y\otimes R)$. At $n=12$ omit the terms involving $k$ or its coefficient. Write

$$
D_M u=V(H_M(u))+\alpha_u(a) k,\quad H_M(u)\in Y\otimes R,
       \qquad t_u(a)=b^tH_M(u),\quad G_b(a)=W D_M k .
$$

The functions of $a$ are well defined and linear, since adding radial matrices to $M$ changes none of them. Exchange gives

$$
a' t_u(a)+\alpha_u(a)G_b(a')=a t_u(a')+\alpha_u(a')G_b(a).       \tag{10}
$$

With $a,a'$ independent in $\ker\alpha_u$, we obtain $t_u=0$ there. Consequently $t_u=\alpha_u\tau$ with one common row $\tau$. To justify commonality, if the nonzero $\alpha_u$'s are proportional use linearity and the vanishing of $t_u$ when $\alpha_u=0$. Otherwise compare two independent ones and their sum, then compare each other nonzero one with an independent member. Choosing $H_0\in Y\otimes R$ with $b^t H_0=\tau$ therefore puts all the six-dimensional images in

$$
V(D_0\otimes R)+\langle k+V(H_0)\rangle ,
$$

of dimension at most nine. For $n=12$ the first summand alone suffices.

For $u,v\in C_y$ independent, their two images meet in at least three dimensions. Take injections $P_1,P_2:\mathbb C^3\to\mathcal M$ with $D_{P_1t}u=D_{P_2t}v$ for all $t$. Every nonzero combination of $P_1,P_2$ is injective, since $P_1 t=\lambda P_2t$ for $t\ne0$ would violate injectivity for $\lambda u-v$. For $\alpha_i=a_i|_{\mathcal M}$ and $i\in\operatorname{supp}u$, the three two-minors of the rows $\alpha_i P_1,\alpha_i P_2$ vanish. These are three independent quadrics in a variable row $\alpha$ on $\mathcal M$. A dependence would give a nonzero skew $3\times3$ matrix $J$ with $P_1 J P_2^t$ skew. Its image would then be both $P_1(\operatorname{im}J)$ and $P_2(\operatorname{im}J)$. The induced invertible endomorphism $P_2^{-1}P_1$ of that nonzero space has an eigenvector, a contradiction. We have proved, for every nonzero $u\in C_y$,

$$
\dim\langle\alpha_i^2:i\in\operatorname{supp}u\rangle
                                  \le21-3=18 .                    \tag{11}
$$


## 2. The derivative gives at least twenty squares

Suppose a nonzero $u\in C_y$ gives $\alpha_u=0$ generally, including the case $n=12$. Then $D_M u=V(H_M(u))$ with $H_M(u)\in D_0\otimes R$. Choose such a word rationally on an open flag chart and shrink so that its support $I$ is constant. This uses only solution of linear systems of constant generic rank. Any tangent $T_0:D_0\to K/D_0$ is allowed. Indeed first move $D_0$, then extend $Y$ containing it and choose $x,p$ by solving the two independent anchor equations. Finally extend $M$ in the six-space so that $\dot M|_{D_0}=-\bar M T_0$, with $\bar M$ the quotient action of $M$. The derivative of $u$ is taken along the flag motion independently of $M$.

Differentiate $W D_M^2u=0$. The result is

$$
W D_M^2\dot u=2\bar M T_0 H_M(u).         \tag{12}
$$

As $T_0$ runs through the four matrix units, the entries on the right give the products of every entry of $\bar M$ with every entry of $H_M(u)$. Each list of linear forms spans all six dimensions, by injectivity. Thus the squares on $I$ span all 21 dimensions, contradicting (11). This settles $n=12$, and for $n=13$ makes $u\mapsto\alpha_u$ injective.

At $n=13$, (10) implies that every scalar coordinate of $G_b(a)+a\tau$ is proportional to each nonzero $\alpha_u$. There are two independent such functionals, hence $G_b(a)=-a\tau$. Keep the flag fixed except for the plane $D_0$ in $Y$. Choose three independent general covectors $b_1,b_2,b_3$ and choose a single $H\in Y\otimes R$ with $b_i^t H=-\tau_{b_i}$. The three families of restrictions $a b_i^t$ span $\operatorname{Hom}(Y,O)$, and the two radial directions annihilate $k$ under decoding. Thus $z=k-V(H)\ne0$ satisfies

$$
W D_M z=0\qquad(M\in L).
$$

The common kernel on all of $L$ meets $V(Y\otimes R)$ trivially since $S$ contains no rank-one member. As it lies in $\mathcal N$, the common kernel is the fixed line generated by $z$, independently of the flag.

Use this $z$ in place of $k$. Equation (10) now gives $t_u=0$ for every $u$. The physical part $H_M(u)$ has columns in $D_0$ and the map $M\mapsto H_M(u)$ has rank at least five, since at most one direction was removed from an injective map. Choose a nonzero rational section $u\in C_y$ on a general flag chart, of constant support. Equation (12) holds again, because the additional $z$ term is killed by $WD_{\dot M}$. The products on its right now span at least twenty dimensions. In coordinates extending five independent entries of $H_M(u)$, only the square of the last coordinate may be missing. This contradicts (11) and proves (9).

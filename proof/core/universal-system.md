# A simultaneous system without a bound on the word span

Use the complex length-40 setup of [radial evaluation](../planes/radial-kernel.md) and [the point-plane calculation](../planes/point-plane.md). Let

$$
\mathcal S=\sum_{y\ {\rm general}}\mathscr E_y
       \subset \operatorname{Hom}(O,\mathbb C^{38}/V),\qquad
 \Pi=\sum_{y\ {\rm general}}U_y .
$$

Here $V$ stands both for the injective evaluation of matrices $K\otimes J$ and its image. Write $\mathcal Q$ for the trace-free symmetric bilinear maps $O\times O\to O\otimes J$. In other words the trace of $x\mapsto\psi(x,a)$ is zero for every $a$, componentwise in $J$. Every symmetric map has a unique decomposition into a trace-free one and $x\otimes b(a)+a\otimes b(x)$, since the latter has trace $5b(a)$.

We will construct linear maps

$$
F:O\otimes\mathcal S\to\mathbb C^{38},\qquad
     R:\mathcal S\to\operatorname{Hom}(L,J),\qquad
     p:\mathcal S\to K\otimes\mathcal Q
$$

such that, for $p(s)=\sum_j k_j\otimes\psi_j$,

$$
[F(a,s)]=s(a),\qquad
       WD_M F(a,s)=a\otimes R_s(M)+\sum_j\psi_j(Mk_j,a).
                                                               \tag{1}
$$

For every general $y$, $p(\mathscr E_y)\subset Y\otimes\mathcal Q$ with $Y=\ker y$. No bound on $\dim\Pi$ is used.

## 1. The local calculation

For a general $y$, set $P_y=\{x:xy\in L\}$. For $\lambda\in U_y$ write

$$
D_{xy}\lambda=V(B_x^\lambda),\qquad
  B_x^\lambda\in Y\otimes J,\qquad
  A_b\lambda\in\mathscr E_y,\quad b\in Y^* .
$$

In the radial identification $A_b\lambda$ represents $x\mapsto b B_x^\lambda$. Also $[D_M\lambda]=(A_b\lambda)(a)$ if $M|_Y=a b$. Choose $b_0$ with $A_{b_0}$ invertible, as allowed by the [proper quartic](../pencil/planes38.md) §5. For $s\in\mathscr E_y$, a preliminary lift $F_0(a,s)$ is $D_M A_{b_0}^{-1}s$, with $M|_Y=a b_0$ chosen linearly in $a$. Such lifts of first matrices exist because $Ay,Ny$ are independent. Then

$$
WD_{xy} F_0(a,s)=a\otimes s_x ,
$$

where $s_x\in J$ is the radial value of $s$ at $x$. Choose a bilinear extension of $s_x$ to $R_s^0(xy)$ on $L$. Thus for each $s$ the difference

$$
WD_M F_0(a,s)-a\otimes R_s^0(M)
$$

depends on $M$ only through $M|_Y$. For $M|_Y=x b$, denote this difference by $H_s(x,b,a)$.

When $M|_Y=x b$, we have

$$
D_M\lambda =F_0(x,A_b\lambda)+V(G_M),\qquad G_M\in Y\otimes J.
$$

Indeed the equality is given modulo $V$, and applying $WD_{p y}$ to the difference gives zero for every $p\in P_y$. Now take $M|_Y=x b,\ N|_Y=a c$ and commute the two diagonal matrices on $\lambda$. The terms involving $G_M,G_N$ have output in $\langle a,x\rangle\otimes J$, hence

$$
H_{A_c\lambda}(x,b,a)\equiv H_{A_b\lambda}(a,c,x)
                       \pmod{\langle a,x\rangle\otimes J}.       \tag{2}
$$

For $c=b$ and general $b$, $A_b$ is invertible. Thus the skew part of $H_s(x,b,a)$ in $x,a$ lies in $\langle a,x\rangle\otimes J$ for all $s,b$. An alternating map with this property has the form $x\otimes f(a)-a\otimes f(x)$. In a basis $e_i$, compare the coefficients at $e_i,e_j$ of its values at $(e_i,e_j)$ and use $(e_i+e_l,e_j)$ to see that the $e_i$ coefficient depends only on the second argument. The map $f$ is unique and depends linearly on the given alternating map.

Consequently we have a unique decomposition

$$
H_s(x,b,a)=\psi_{s,b}(x,a)
                  +x\otimes f_{s,b}(a)+a\otimes g_{s,b}(x),
       \qquad \psi_{s,b}\in\mathcal Q .
$$

Subtract $V(B_s(a))$ from $F_0(a,s)$, where $B_s(a)\in Y\otimes J$ has $b B_s(a)=f_{s,b}(a)$. Add $g_{s,b}(x)$ to $R_s^0(M)$ when $M|_Y=x b$, extending linearly. This gives (1) on $\mathscr E_y$, with $p(s)$ defined by $b p(s)=\psi_{s,b}$. Finally, in (2) two trace-free symmetric maps of $x,a$ differ by a map whose values are in $\langle x,a\rangle\otimes J$. This difference is zero. Indeed setting $a=x$ gives a quadratic of the form $x\otimes b(x)$ with $b$ linear, by comparing the coordinate polynomials, and trace-freeness kills it. Thus

$$
b\,p(A_c\lambda)=c\,p(A_b\lambda).              \tag{3}
$$


## 2. Uniqueness gives simultaneous lifts

For a sum of local directions $s$ equal to zero in $\operatorname{Hom}(O,\mathbb C^{38}/V)$, the sum of the corresponding $F(a,s)$ is $V(B(a))$ with $B:O\to K\otimes J$ linear. The remaining sums in (1) obey

$$
M B(a)=a\otimes R(M)+\sum_j\psi_j(Mk_j,a).
$$


For $M=xy$ and $x,a\in P_y$ independent, compare this equation with the one reversing $a,x$, using symmetry. This gives $R(xy)=-y B(x)$ for all such $x,y$. The general radial matrices span $L$. To recall a proof, the incidence of $xy\in L$ in the product of the two projective three-spaces is a complete intersection of two independent bilinear equations. The exceptional $y$ where the two anchor values are dependent form a locus of dimension at most one, with the simultaneous zero locus of dimension at most zero. Hence the exceptional fibers have total dimension at most three, whereas the ordinary part is irreducible of dimension four and smooth. The complete intersection is reduced and irreducible. Its forms of bidegree $(1,1)$ are spanned by the two equations, for instance by the twisted Koszul resolution with first term $\mathcal O(-1,-1)$.

Extend $R(xy)=-yB(x)$ to all matrices. The difference

$$
x\otimes yB(a)+a\otimes yB(x)-\sum_j y(k_j)\psi_j(x,a)
$$

vanishes when $xy\in L$. Thus it is $(Ay)(x)U(a)+(Ny)(x)T(a)$ for fixed linear maps $U,T$ into $O\otimes J$, with $A,N$ denoting the anchor matrices. The displayed expression is symmetric in $x,a$, so for every scalar component $u,t$ of these maps,

$$
Ay\wedge u+Ny\wedge t=0 .
$$

If $u,t$ are independent, both anchor images lie in their span, violating full forward support. If their span is a line, a nontrivial anchor combination has rank at most one, again impossible.

Therefore the difference vanishes identically. The trace gives $B=0$, and then $R=0,\ \sum_j k_j\otimes\psi_j=0$. This proves simultaneous well-definedness.

## 3. The word identity

Let $\mathcal T\subset K\otimes\mathcal S$ be spanned by the local tensors $T_{\lambda,y}\in Y\otimes\mathscr E_y$ defined by $b T_{\lambda,y}=A_b\lambda$. Every $T=\sum_i k_i\otimes s_i\in\mathcal T$ has

$$
C_T=(1\otimes p)T\in\operatorname{Sym}^2K\otimes\mathcal Q
$$

by (3). There is a surjection $\pi:\mathcal T\to\Pi$ taking each local tensor to its word. In fact for any expression by local tensors, and the corresponding sum $\lambda$ of actual words, one has

$$
[D_M\lambda]=\sum_i s_i(M k_i).
$$

If $T=0$ then $\lambda$ belongs to every $U_y$ at general $y$, hence vanishes because two general fibers are disjoint by the nonzero quartic. Thus $\pi$ is defined. Write $TR(M)=\sum_i k_i\otimes R_{s_i}(M)$. We have

$$
\begin{split}
    D_M\pi(T)&=V(TR(M))+\sum_i F(Mk_i,s_i),\\
    \frac12 WD_M^2\pi(T)&=MTR(M)+\tfrac12 C_T(M,M).
 \end{split}                                                        \tag{4}
$$

In the last expression $k\otimes l\otimes\psi$ is evaluated as $\psi(Mk,Ml)$.

Indeed, in the first line the difference is $V(K_M)$ for some linear $K_M$, by the equality of classes above. Commuting two diagonal matrices on $\pi(T)$ and applying $W$, (1) and the symmetry of $C_T$ give $M K_N=N K_M$. For $N=xy$, every $M K_N$ then takes values in $\langle x\rangle$. But evaluation of $L$ at any fixed nonzero inner column is onto, so $K_N=0$. Radial spanning gives $K=0$. Applying $WD_M$ now proves the second identity.

At this point no injectivity of $\pi$ is needed or claimed. The rank-four injectivity of the local maps to $\mathscr E_y$ refers to a general $b$ at a general $y$.

## 4. The degree of the word bundle is exactly the dimension of the simultaneous coefficient space

Put $s=\dim\mathcal S$, $d$ the Plücker degree of the saturated $U_y$ on a general line. We claim

$$
\dim\mathcal T=4+s,\qquad d=s,\qquad
               \deg \mathscr E|_{\ell}=4-s.                      \tag{5}
$$

The last assertion follows from the first two and the point-plane calculation.

For general $y$, the map $T\mapsto y T:\mathcal T\to\mathcal S$ is onto. Indeed $\mathcal S$ is spanned by finitely many general $\mathscr E_z$, each the image of the local four-space at $z$ under contraction by $y$, by the nonzero quartic. Moreover, its maximal minors have no common divisor as functions of $y$. For any fixed irreducible divisor, at general $z$ the quartic in $y$ obtained by contraction at $z$ cannot vanish on the divisor identically. Each irreducible factor is a cone with vertex $z$. A fixed nonconstant polynomial cannot depend only on coordinates modulo a general $z$, since its directional derivative would then be zero in all directions. Choose finitely many such $z$ spanning $\mathcal S$ and take $y$ general on the specified divisor to prove the assertion.

If $\pi(T)=0$, the map

$$
xy\longmapsto (yT)(x)
$$

extended linearly to all matrices vanishes on $L$. Consequently
$(yT)(x)=(Ay)(x)q_1+(Ny)(x)q_2$ for fixed quotient classes $q_i$. If also $yT=0$ at any one $y$ with independent anchor values, these classes are zero, so $T=0$. Thus at all such $y$, $\pi$ is injective on the contraction kernel. At general $y$, this kernel maps into $U_y$ by the diagonal equations, and it contains its entire local copy from §3. It therefore has dimension four, proving the dimension formula. On a general line it has constant dimension four and maps isomorphically to the saturated word bundle, by injectivity and agreement on the dense open set. The exact sequence on the line

$$
0\longrightarrow U\longrightarrow\mathcal T\otimes\mathcal O
         \longrightarrow\mathcal S\otimes\mathcal O(1)\longrightarrow0
$$

gives $d=s$.

In particular on any general line $\ell$, each regular section of $U^*|_\ell$ comes from a unique element of $\mathcal T^*$, by dualizing and using acyclicity of $\mathcal O(-1)$. The analogous assertion for $\mathscr E^*|_\ell$ and $\mathcal S^*$ follows from $\mathscr E\simeq U(1)$. Indeed a functional on $\mathcal S$ vanishing on all the fibers of $\mathscr E$ along this line vanishes on every $bT$ with $T\in\ker(y\,\cdot\,)$, $y\in\ell$, and $b\in K^*$ arbitrary. These kernels span $\mathcal T$ by the dual exact sequence, and $b\mathcal T=\mathcal S$ for general $b$. The dimensions are both $s$, since $\mathscr E^*|_\ell$ is globally generated of rank four and degree $s-4$.

## 5. All the symmetric projections

Let

$$
\mathcal P=\{q:\mathcal S\to K\text{ linear} :
                      y q|_{\mathscr E_y}=0\text{ for general }y\}.
$$

Then

$$
\dim\mathcal P=s-4,\qquad
      (y q)(zT)=(z q)(yT)\quad(q\in\mathcal P,\ T\in\mathcal T).   \tag{6}
$$

For general $y$, evaluation $q\mapsto yq$ identifies $\mathcal P$ with the annihilator of $\mathscr E_y$ in $\mathcal S^*$.

First, a linear section $yq$ zero at a given general $y$ vanishes identically. Indeed restrict it to a general line through that point. Dividing by the linear form of the point on this line leaves a constant functional annihilating all the fibers on the line. Such a functional is zero by §4. Taking general lines gives the assertion.

For surjectivity, let $a\in\mathscr E_y^\perp$. For every $z$, the functional $T\mapsto a(zT)$ vanishes on $\ker(y\,\cdot\,)$. It therefore has the form $b_z(yT)$ for a unique $b_z\in\mathcal S^*$, linear in $z$. For general $z$, $y\ker(z\,\cdot\,)=\mathscr E_z$, so $b_z$ annihilates $\mathscr E_z$. Thus $b_z=zq$ for some $q\in\mathcal P$. Taking $z=y$ gives $yq=a$. By uniqueness, starting with any $q$ gives (6) at general $y$, hence everywhere.

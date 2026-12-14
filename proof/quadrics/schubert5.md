# A Schubert component when the simultaneous coefficient space has dimension five

Use [the simultaneous identities](../core/universal-system.md), [the reduction to two projections](../core/two-projections.md) and [the square-divisor calculation](square-divisor.md). Work in the case $s=5$. Choose a splitting $\mathcal S=K\oplus\mathbb C\eta$ of the unique symmetric projection. There is a nonzero quadratic $Q$ on $K$ such that

$$
\mathcal T=\{T_C=(C,L(C)): C\in Q^\perp\subset\operatorname{Sym}^2 K\},
       \qquad L:Q^\perp\longrightarrow K.
$$

Use any linear extension of $L$ to all symmetric matrices. A change of splitting allows $L(C)\mapsto L(C)-C\phi$ for a fixed $\phi\in K^*$.

Suppose there is a three-dimensional component equal to

$$
\{D:D\cap K_0\ne0\},\qquad\dim K_0=2,
$$

with deficient supported squares. Write $t\in K_0$ for the general intersection point, $k\in K$ for a general vector and $D=\langle t,k\rangle$, $Y=\langle K_0,k\rangle=\ker y$. Write $b$ for the degree of its intrinsic word on this line with $k$ fixed. If $b\ge3$, we show that there is a single choice of splitting for which the following condition holds.

$$
Q=c e,\quad 0\ne c\in K_0^\perp,\quad
     L\bigl(\operatorname{Sym}^2Y\cap Q^\perp\bigr)\subset K_0
           \quad\text{for general }Y\supset K_0.                         \tag{1}
$$

We use $\odot$ for the symmetrized product, with $v\odot v=v^2$. Here $Q$ is the annihilator of the global symmetric hyperplane. It is distinct from the relation on the six-dimensional first space in the square-divisor calculation.

## 1. Three preliminary facts

* Only finitely many projective $z$ satisfy $Q(z^2)=0,\ L(z^2)\in\mathbb Cz$. Otherwise a general hyperplane meets their closed set. A corresponding tensor $T_{z^2}$ then lies in a general local four-space, where rank one is impossible by §1 of the reduction to two projections. In addition, for any such point with $L(z^2)=\alpha z$,

$$
\operatorname{rank}R_{(z,\alpha)}|_{L_z}\le1 .
$$

Indeed the word there has physical lift $z\otimes R_{(z,\alpha)}(M)$ for $Mz=0$, so the [physical row-plane inequality](../pencil/rows.md) applies directly.
* For a general $D$ on this component there is a unique projective $C_D\in\operatorname{Sym}^2D$ with $Q(C_D)=0,\ L(C_D)\in D$. This follows by the kernel identification at an ordinary radial direction through $D$ and uniqueness of the intrinsic word. Conversely the simultaneous formula produces this word by the linear map $\pi$ on $T_{C_D}$. On a general point line its degree $b$ is therefore at most the degree of $C_D$. We can use a general $Y$ through $K_0$ and then a general $k\in Y$, since $k\mapsto\langle K_0,k\rangle$ is dominant. All planes in $Y$ meet $K_0$, so $D$ then ranges over the plane of hyperplanes of $Y$.
* For this general $Y$, there is a fixed subspace $N$ of dimension at least two of radial first inputs $xy$ belonging to the original fourteen-space, such that

$$
T_{C_D}R(N)\subset t\otimes J .                  \tag{2}
$$

The lift is injective on $N$. To see the fixed choice, take the image of a deficient-square relation at one general $D$ in $Y$. By §3 of the square-divisor calculation its members kill all of $Y$. The same relation works at the other general $D$'s as the finite support of the intrinsic word is constant there, and the conormal is $y\otimes t$. The assertion follows from the derivative identity and generic injectivity in that calculation.

We will also use the seven-space obstruction from §3 of the reduction to two projections. Specifically, it is impossible, after any change of splitting, that $\dim\ker L|_{Q^\perp}\ge7$. Indeed choose a seven-space of $C$'s in this kernel. Its tensors are $(C,0)$, with symmetric projection entirely in one direction. The last part of that section applies. For clarity, their map to actual words is injective by the same bilinear argument: for $T_C$ with $\pi(T_C)=0$, the element $(Cz,0)$ kills $P_z$ for general $z$. If $C$ has rank at least two, take a general pair $w,z$ with $wCz=0$, each separately general. Then $(Cz,0)\ne0$ lies in $\mathscr E_w$, whose nonzero members are injective on the outer four-space. Rank one is impossible by evaluation on $L$. The annihilating net of quadrics has only finitely many common projective zeros by the first preliminary fact. On general hyperplanes contraction on the local three-dimensional symmetric subspace supplies infinitely many rank-two supports, exactly as in that section. Thus its complementary-plane argument and the lower and upper row-image length bounds apply.


## 2. Two independent restricted quadrics give degree at most two

Fix $Y$ as in §1. Put

$$
U=\{C\in\operatorname{Sym}^2Y:Q(C)=yL(C)=0\}.
$$

Suppose $\dim U=4$. In coordinates $a\in Y^*$ put $D=\ker(a:Y\to\mathbb C)$, so $C_D$ belongs to the kernel of the three-by-four matrix $U\to Y,\ C\mapsto Ca$. This matrix has generic rank three. Otherwise the pencil $U^\perp$ would contain a nonzero product $a d_a$ for each general $a$. Each product has at most two projective linear factors, so these $a$'s occupy at most one dimension.

If its four maximal minors have any common factor, they provide, after division, projective coordinates of degree at most two for $C_D$. In particular their restriction to the line of $D$'s through general $k\in Y$ gives $b\le2$. Suppose they have no common factor. Then on $U$

$$
L(C)=C\phi
$$

for some $\phi\in Y^*$. Indeed the row $aL(C)$ in the four columns is in the rational row span of $Ca$, since it kills its kernel at general $a$. Its three unique coefficients, rational and homogeneous of degree zero, can be computed by any nonzero three-by-three minor. Hence there is no irreducible pole divisor and the coefficients are constant. Extend $\phi$ to $K$ and change splitting so that $L(U)=0$. Also the $C_D$'s span $U$, since an annihilating constant row would by the same argument have polynomial coefficients of degree minus one and would be zero.

Choose a nonzero $c\in Y^*$ annihilating $K_0$. Let $d$'s be all functionals on $Y$ obtained from $u\mapsto R_{(u,0)}(M)$, for $M\in N$, by applying scalar row tests. There is some nonzero $d$ by injectivity of the physical lift. Equation (2) gives $c\odot d\in U^\perp$ for every such $d$. These $d$'s span exactly one line. Otherwise both pencil quadrics are divisible by $c$, and the entire projective line of $K_0$ supplies pure tensors. Thus

$$
R_{(u,0)}(M)=d(u)r(M)\quad(u\in Y,\ M\in N)
$$

with $\operatorname{rank}r\ge2$.

Every common projective zero $z$ of this pencil therefore belongs to $K_0\cap\ker d$. In fact $T_{z^2}=(z^2,0)$ is pure, so $z\in K_0$ by finiteness and generality of $Y$. Also $N\subset L_z$, and the first preliminary fact gives $d(z)=0$.

If $d,c$ are independent, the other generator $q$ of the pencil restricts on each of the two lines $c=0$, $d=0$ to a nonzero binary quadratic with only their intersection as a zero. Thus $q\in\operatorname{Sym}^2\langle c,d\rangle$. Each pencil member splits as a binary quadratic. For every $a\in\langle c,d\rangle$, evaluation at the point of the binary line annihilated by $a$ gives a pencil member divisible by $a$. Hence all four minors vanish on a line, contrary to coprimality.

Suppose $d=c$, after scaling. Write $U^\perp=\langle c^2,q\rangle$, and take a zero $z$ of the nonzero binary quadratic $q|_{K_0}$. There is a truncated vector

$$
v=z+\epsilon p \pmod{\epsilon^2}
       \quad\text{or}\quad
          v=z+\epsilon u+\epsilon^2 p\pmod{\epsilon^3}
$$

satisfying $v^2\in U$ over the truncated algebra, with $u\in K_0,\ p\in Y\setminus K_0$. Indeed for a simple zero one chooses $p$ with $q(z,p)=0$, by adjusting in $K_0$. The same choice is automatic if $z$ is in the radical of $q$. In the remaining double-root case take $u\in K_0$ with $q(u,u)\ne0$ and choose $p$ satisfying $2q(z,p)=-q(u,u)$. The equation $c(v)^2=0$ holds in both truncations.

Now $T_{v^2}=(v^2,0)$ gives an actual word over the truncated algebra for which the physical lift on $Mv=0$ is $v\otimes R_{(v,0)}(M)$. By the [local row bound](../core/socle-rows.md), its row image there has socle dimension at most one. But all $M\in N$ kill $Y$, and the values $R_{(v,0)}(M)=\epsilon^{m-1}c(p)r(M)$, with $m$ the truncation length, span at least two socle dimensions. This contradiction proves $b\le2$ whenever $\dim U=4$.


## 3. Gluing on the pencil of hyperplanes

It remains to study $\dim U=5$, since $Q$ cannot vanish identically on every hyperplane in the pencil. For general $y\in K_0^\perp$ we have

$$
yL|_{\operatorname{Sym}^2Y}
                          =\lambda(y)Q|_{\operatorname{Sym}^2Y}
$$

with $\lambda$ rational homogeneous of degree one. Poles are possible only where $Q$ is divisible by the corresponding $y$.

If $Q$ has no factor in $K_0^\perp$, then $\lambda(y)=y(v)$ for a constant $v\in K$. Subtract $Q(C)v$ from the extension $L(C)$, with no change on $Q^\perp$. For every $x\in K$, the vector $L(x^2)$ now belongs to $\langle K_0,x\rangle$. Consequently for a basis $c,d$ of $K_0^\perp$, the pair $(cL(x^2),dL(x^2))$ is $(c(x),d(x))$ times a common linear form in $x$, by coprimality. Subtract the corresponding $C\phi$ to put the image of $L$ inside $K_0$. This contradicts the seven-space obstruction.

Thus $Q=c e$ for some $c\in K_0^\perp$. The hyperplane identity says $L(C)\in Y$ whenever $C\in U=\operatorname{Sym}^2Y\cap Q^\perp$ for general $Y\supset K_0$. We show one can further arrange $L(U)\subset K_0$ by one change of splitting for all such $Y$.

If $e\notin K_0^\perp$, complete $c$ to a basis $c,d$ of $K_0^\perp$. The cubic $c(x)dL(x^2)-d(x)cL(x^2)$ vanishes on $e=0$, by the hyperplane identity with $y=c(x)d-d(x)c$. On this hyperplane $c,d$ are independent. As before a common linear shift makes $cL$ and $dL$ vanish on $\operatorname{Sym}^2(\ker e)$. They now have the form $e h_1,e h_2$ with $h_i$ linear. For general $y=a c+b d$, the form $a h_1+b h_2$ restricted to $\ker y$ is a multiple of $c$, since $e$ is not zero there. Thus $h_1,h_2\in K_0^\perp$. This gives the desired conclusion, since $C e\in Y\cap\ker c=K_0$ for $C\in U$. In fact the projection of $L(C)$ to $K/K_0$ on all $Q^\perp$ has the form $v\,d(C e)$ for a fixed $v\in K/K_0$. If $c(v)=0$, one more shift by a multiple of $e$ makes this projection zero and gives the seven-space contradiction.

If $e\in K_0^\perp$, then $U=K_0\odot Y$ for general $Y\supset K_0$. Thus $L$ maps $\operatorname{Sym}^2K_0$ into $K_0$. For each $t\in K_0$ the map $x\mapsto L(t\odot x)$ on $K/K_0$ preserves every general line. It is scalar, with the scalar linear in $t$. A single change of splitting cancels all these scalar parts, giving $L(K_0\odot K)\subset K_0$.

## 4. Both residual cases have degree at most four

For a general fixed $k$, put $D=\langle t,k\rangle$ as $t$ varies on the parameter line $\mathbb P K_0$. Choose $k$ so $c(k)e(k)\ne0$. The condition $Q(C)=0$ on $\operatorname{Sym}^2D$ is exactly $C e\in\langle t\rangle$. In the basis

$$
t^2,\qquad B(t)=t\odot k-\frac{e(t)}{2e(k)} k^2
$$

of this two-space, the images under $L$ belong to $K_0$ by (1). The one residual equation is $t\wedge L(C)=0$ on $K_0$, so

$$
C_D=(t\wedge L(B(t)))\,t^2-(t\wedge L(t^2))\,B(t)
$$

up to scale. This formula is nonzero generically by uniqueness. Its degree is four. Consequently $b\le4$.

Write $N=N_y$ as in §1. On the general $D$, the matrix $C_D$ has rank two. To see this, the coefficient of $B(t)$ is nonzero for general $t$, as otherwise every general $t$ is a pure point. In the case $e\in K_0^\perp$, the determinant in the basis $t,k$ is then nonzero. If $e\notin K_0^\perp$ and the rank is one, the supporting point must be $l\in D\cap\ker e$, by $C_D e\in\mathbb Ct$ and the nonzero coefficient. But $L(l^2)\in D$ would then hold for every general $D=\langle l,t\rangle$. For general $l\in\ker e$ one can indeed vary $t$ generally in $K_0$. Thus $L(l^2)\in\mathbb C l$, contrary to finiteness of pure points.

Finally (2) applied to the $c$-contraction gives

$$
R_{(u,0)}(M)=0
       \qquad(M\in N_y,\ u\in Y\cap\ker e).                         \tag{3}
$$

In fact $cL(C_D)=0$, and $C_D c$ spans $D\cap\ker e$ by rank two. As $D$ varies in $Y$ these directions fill $Y\cap\ker e$.

Thus only the two special forms of §3 can carry a Schubert line of degree three or four under the stated square-deficiency hypothesis. The possible endpoint losses in those two forms are not excluded by this argument.

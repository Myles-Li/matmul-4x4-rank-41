# A conic of special normals cannot carry a degree-three word at $s=5$

Assume the five-dimensional simultaneous system of [the Schubert reduction](schubert5.md), with deficient supported squares. Let the curve $\mathcal C\subset\mathbb P K^*$ of special normals be a smooth plane conic as in [the square-divisor calculation](square-divisor.md), §3. In this case the deficient relation has rank three. We prove $b\le2$ on the general horizontal lines of planes described in §3 of that calculation. We allow arbitrary loss of physical injectivity at special points.

Keep the notation

$$
T_C=(C,L(C)),\quad C\in Q^\perp\subset\operatorname{Sym}^2K,
       \qquad \mathcal S=K\oplus\mathbb C\eta.
$$

Let $z$ span the common kernel of the covectors on $\mathcal C$. For general $y\in\mathcal C$ choose a tangent lift $\dot y$ and put

$$
Y=\ker y,\qquad K_0=Y\cap\ker\dot y.
$$

The plane $K_0$ depends on $y$ here. A general plane $D\subset Y$ is on the component under study, with $D\cap K_0=\mathbb Ct$. Its unique projective tensor is $T_{C_D}$, where $C_D\in\operatorname{Sym}^2D$ and $L(C_D)\in D$. Its physical lift at the three-space $N=P_y$ of radial first inputs is injective and lies in $t\otimes J$.

Argue by contradiction assuming $b\ge3$. For general $Y$, the space

$$
U_Y=\{C\in\operatorname{Sym}^2Y: Q(C)=yL(C)=0\}
$$

has dimension five. Indeed [the Schubert reduction](schubert5.md), §2, rules out dimension four without changing its proof. That argument only used that every plane in $Y$ meets $K_0$, the above physical condition for $N$, and that any of the finitely many pure points lying in general $Y$ belongs to $K_0$. The latter assertion holds because a normal on a plane conic passes through a fixed inner point generally only when the inner point is $[z]$.

## 1. Two factors on the conic

For $y$ general on $\mathcal C$, write

$$
yL(C)=\lambda_y Q(C)+g_y(C y)                  \tag{1}
$$

for all $C$, with $g_y\in K^*$. This follows from the dimension just computed. The coefficients can be chosen rationally in $y$ on an open chart. Thus they are defined away from finitely many points of the conic.

We claim that $Q$ is a product of two linear forms belonging projectively to $\mathcal C$, allowing equality. Otherwise on some irreducible surface component of $Q(x^2)=0$ neither of the two normals of $\mathcal C$ annihilating a general $x$ is among those finitely many exceptions. These normals are distinct generically on that surface, unless the surface is the quadratic cone where the line $y(x)=0$ is tangent to $\mathcal C$. In the latter case use the value and the first derivative of (1) at the double intersection. In either case

$$
L(x^2)\in\langle x,z\rangle .
$$

Indeed in the double case both $y(x)$ and $\dot y(x)$ vanish. The assertion extends by closedness to the entire surface off $[z]$.

On this surface away from $[z]$, the coefficient of $z$ in the last expression is a regular homogeneous function of degree two. One can solve for it by a two-by-two minor wherever $x,z$ are independent. On a general projective plane section avoiding $[z]$, it is a section of $\mathcal O(2)$ on a complete curve and must have a zero, by positive degree. Hence every such section contains a pure point, contradicting finiteness. This proves the claim.

In particular $Q(z\odot v)=0$ for every $v$. Moreover $Q(w^2)\ne0$ whenever $w\in K_0\setminus\langle z\rangle$ for the general $Y$. The only point of the conic in the projective tangent line $\mathbb P\langle y,\dot y\rangle$ is $[y]$.


## 2. A nonzero value over the common line

For general $v\in K$, the two conic normals annihilating $v$ are distinct and ordinary points of (1). Applying (1) with $C=z\odot v$ gives $L(z\odot v)\in\langle z,v\rangle$. Also $L(z^2)\in\langle z\rangle$. Consequently the induced linear endomorphism of $K/\langle z\rangle$ is scalar. Subtracting $C\phi$ with suitable $\phi(z)$, we obtain

$$
L(z\odot v)=\rho(v)z
                            \quad\text{for all }v\in K.             \tag{2}
$$

Put $\alpha=\rho(z)$. We have $\alpha\ne0$.

In fact if $\alpha=0$, choose a complement $B$ to $z$, and write $v=z+u$ with $u\in B$. The pure equations are $Q(v^2)=0$ and the three coordinates of $L(v^2)_B-L(v^2)_z\,u=0$ in this splitting, since the $z$-coordinate of $v$ is one. All four equations have zero constant and linear parts. Their quadratic parts span at most four dimensions in $\operatorname{Sym}^2 B^*$. The annihilator contains a symmetric bilinear form $b_*$ on $B^*$ of rank at least two, since a linear pencil cannot consist entirely of symmetric matrices of rank at most one. Define a local algebra

$$
A=\mathbb C\oplus (B^*/\operatorname{rad} b_*)
                             \oplus\mathbb C\epsilon
$$

by multiplying two middle terms to their pairing times $\epsilon$, with all products of $\epsilon$ by the maximal ideal zero. It is Gorenstein with socle $\mathbb C\epsilon$ and has dimension at least four. Taking as $u$ the vector with entries the images of the three coordinates of $B$, all four equations vanish over $A$. Thus $T_{v^2}$ is pure over $A$ and $v$ generates this algebra. Its word has a unit coordinate, since the tensor reduces to $z\otimes(z,0)$ with nonzero word, as follows by evaluating the first simultaneous identity modulo $V$ with $Mz$ arbitrary. On the kernel of $M\mapsto Mv$ the same identity gives the lifted word equation of [the local row lemma](../core/socle-rows.md). Its length bound rules out this algebra, proving the assertion.

## 3. All three contractions occur

Use (1) after the change of splitting in (2). Fix general $y$ and work with this $Y$ only. Differentiation of (1) for $C\in U_Y$ gives

$$
\dot y L(C)=g_y(C\dot y).
$$

Replace $L(C)$ by $L(C)-C g_y$, changing $R$ to the corresponding coordinates. Now $L(U_Y)\subset K_0$. Taking $C=z\odot v$ for $v\in Y$ in the differentiated equation and using (2) gives $g_y(z)=0$. Thus (2) still holds on $Y$ with a possibly changed $\rho$, and $L(z^2)=\alpha z$ remains unchanged.

We prove

$$
\operatorname{span}_{D\subset Y} C_D \dot y=Y,   \tag{3}
$$

using general $D$. Split $Y=\mathbb Cz\oplus B_2$ with $B_2$ two-dimensional. Put $c=\dot y|_{B_2}$, let $w\in B_2$ span $\ker c$, and take planes $D$ that are graphs of $f:B_2\to\mathbb C z$, identifying $f$ with a linear functional. Symmetric tensors supported on them are

$$
C=\bar C + 2z\odot(\bar C f) + f(\bar C f)z^2 .
$$

The condition $Q(C)=0$ puts $\bar C$ in a two-space $U'\subset\operatorname{Sym}^2 B_2$. A general $\bar C$ there is invertible. The map $\bar C\mapsto\bar Cc$ on $U'$ is an isomorphism, since its only possible kernel direction $w^2$ violates $Q(w^2)\ne0$.

Write $L(\bar C)=a(\bar C)z+d(\bar C)w$. The remaining condition $L(C)\in D$ is the single equation

$$
a(\bar C)+2\rho(\bar C f)+\alpha f(\bar C f)
                                      -d(\bar C)f(w)=0.           \tag{4}
$$

If (3) fails, some nonzero functional $g+\gamma z^*$ on $Y$ annihilates $C_D\dot y$ for general $D$. Here $g\in B_2^*$ and $z^*(z)=1$ with $z^*(B_2)=0$. In addition to (4) we would have

$$
(g+\gamma f)(\bar Cc)=0 .
$$

These are proportional linear equations on $U'$ for every general $f$. If $\gamma=0$, equation (4) would vanish identically in $f$ for a fixed nonzero $\bar C$ with $g(\bar Cc)=0$. This contradicts its quadratic term. Otherwise the coefficients of the last equation in a basis of $U'$ are two independent affine coordinates of $f$, by the isomorphism above. They are coprime. Thus the proportionality multiplier is polynomial of degree at most one. Taking top homogeneous parts, with scalar factors absorbed, gives

$$
f(\bar C f)=h(f)f(\bar C c)
                           \qquad(\bar C\in U')
$$

for a nonzero linear form $h$. Choose $f_0\ne0$ with $h(f_0)=0$. Then $U'$ is the hyperplane annihilated by $f_0^2$. For $v\in B_2$ spanning $\ker f_0$, one has $v^2,v\odot u\in U'$ for all $u$, and $c(v)\ne0$. Substitution of $v^2$ yields $h(f)=f(v)/c(v)$. Substituting $v\odot u$ for $u$ independent of $v$ would then give $f(u)c(v)=f(v)c(u)$ identically, impossible. This proves (3) including the repeated-factor case.

Finally, contracting the physical lift on $N$ by $\dot y$ gives zero since it has columns in $t\subset K_0$. We have $\dot y L(C_D)=0$, so this contraction is $R_{(C_D\dot y,0)}|_N$. By (3) all $R_{(u,0)}$ for $u\in Y$ vanish on $N$. The entire physical lift there is now $L(C_D)\otimes R_\eta|_N$, forcing $R_\eta|_N$ to have rank three. But $N\subset L_z$, and the pure point $T_{z^2}=z\otimes(z,\alpha)$ therefore has row rank three on $N$, since $\alpha\ne0$. This violates the [physical row-plane inequality](../pencil/rows.md), as in §1 of the Schubert reduction. The contradiction proves $b\le2$.

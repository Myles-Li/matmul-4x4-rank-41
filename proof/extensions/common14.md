# The common image line at fourteen simultaneous dimensions

Work over the complex numbers at exact length 40, in the full-column orientation of the fourteen-dimensional profile, with the assumptions and notation of [the fourteen-dimensional proof](case18.md), §§1–4. Fix a general radial hyperplane $Y=y^\perp\subset K$. Suppose the rank-two maps $G_b:O\otimes R\to O\otimes J$ for general $b\in Y^*$ have varying image planes with a common line. Here $R$ is the two-dimensional extra quotient. We prove this is impossible. The argument covers combined image dimension three or four. The case of constant image plane was treated in [the fourteen-dimensional proof](case18.md), §§6–8.

## 1. Two roots

Let $C_0$ generate the common line. Modulo $C_0$ the family has rank at most one with varying images, so has a common source functional. Indeed two rank-one maps with independent images can have sum of rank one only if their source functionals are proportional. Thus

$$
G_b(s,h)=\xi_h(s)\Gamma(b)+\eta_{b,h}(s)C_0
$$

with $\Gamma,\eta$ linear in $b$, and $\xi,\eta$ linear in $h$.

By [the two-root calculation](case18.md), (7), there are precisely two projective directions $h$ for which $G_b(-,h)$ has rank one. Both the two row forms and the two output directions obtained there are independent, so any combination with two nonzero coefficients has rank two. Each direction must move by [the rank-one calculation](case18.md), §3. Thus $\xi:R\to O^*$ is injective. Otherwise its fixed kernel line would give a fixed root, since $G_b(-,h)\ne0$ for every nonzero $h$ at a general $b$. The combined row space on $O$ has dimension two, already filled by $\xi(R)$. Consequently

$$
G_b(s,h)=\xi_h(s)\Gamma(b)+\xi_{B_b h}(s)C_0
$$

for a linear $b\mapsto B_b\in\operatorname{End}R$.

The directions are the two simple roots of $q_b(h)=\det(h,B_b h)$. Write $h_1,h_2$ for representatives, $\lambda_j$ for the corresponding eigenvalues,

$$
l_j=\xi_{h_j},\qquad C_j=\Gamma(b)+\lambda_j C_0 .
$$

For these representatives take the uniquely normalized multipliers $\widehat u_j$ such that

$$
\alpha_{\widehat u_j}(s)=l_j(s)h_j,\qquad G_b(s,h_j)=l_j(s)C_j .
$$

This is possible by (7) of the two-root calculation and injectivity of $\alpha$.

The system of quadratics $q_b$ has no common projective zero, as that would be a fixed root. Hence $b\mapsto q_b$ has rank two or three. Each $h\in\mathbb P R$ defines a projective line

$$
L_h=\{[b]:q_b(h)=0\}=\mathbb P(z^\perp)
$$

for some nonzero $z=z(h)\in Y$. Take general $h=h_1$ and fix a nonzero representative. The incidence of these pairs is a projective line bundle over $\mathbb P R$, generically two-to-one over the $b$-plane. Thus the general points on this line satisfy the required general conditions. On $L_h$ the eigenvalue $\lambda_1$ is linear in $b$, and so is $\lambda_2=\operatorname{tr}(B_b)-\lambda_1$. Both $C_j$ are given by homogeneous linear forms on this line.

## 2. An equality of projective maps on the line

Put $D=\ker(b:Y\to\mathbb C)$, $X=\{M\in L: MD=0\}$, and $M|_Y=s(M)b^t$. For the unique projective square relation $Q\in\operatorname{Sym}^2 X$, abbreviate $s^*l_j$ by $l_j$ in pairings, so $Q(l_j,l_j)=0$ and $Q(l_1,l_2)\ne0$. Differentiate a root locally in an arbitrary direction $\dot b\in Y^*$ and write

$$
\dot h_j\bmod h_j=\gamma_j(\dot b)h_{3-j}\bmod h_j.
$$

For any $l\in O^*$, [the rank-one calculation](case18.md), (5), gives

$$
\dot b^t H_{\widehat u_j}(Q s^*l)
     =Q(l_j,l_{3-j})\,\gamma_j(\dot b)\, C_{3-j}^{\,t}l .          \tag{1}
$$

Indeed the component along $h_j$ in $\dot h_j$ contributes zero by $Q(l_j,l_j)=0$. Differentiating the simple root shows that $\gamma_1$ has kernel $q_{\dot b}(h_1)=0$, equivalently $\dot b^t z=0$.

Choose projective directions $[M]=[Q s^*l_1]$, $[u]=[\widehat u_1]$. Since $l_1(s(M))=0$, there is no leakage, and (1) gives

$$
[D_Mu]=[V(z\otimes C_2^{\,t}l_1)] .          \tag{2}
$$

Here $D_M$ is the diagonal of first reads and $V$ is the physical second evaluation. The left side is generically nonzero by faithfulness and $l_2(s(M))\ne0$. The right side has projective degree at most one on this line.

## 3. At most one cancellation, of order one

Use primitive homogeneous polynomial representatives $M,u$ of degrees $p,d$ on $L_h\simeq\mathbb P^1$. Both directions are rational by uniqueness of the square relation and the linear equations for the normalized multiplier at the chosen root. Thus the representatives are nowhere zero on this line. At every point $M\in L,\ MD=0$, and $u$ still corresponds to a nonzero physical pair with joint column space exactly $D$. Indeed membership in the fixed paired space $F$ and inclusion of its columns in $D$ are closed conditions, and [there are no pure pairs](../pencil/pure.md).

We have $p,d\ge1$. A fixed $M$ would kill all the planes $D$ on the line and hence all of $Y$, contradicting $l_2(s(M))\ne0$ generically. A fixed $u$ cannot have joint column space equal to a varying $D$.

For each label set $I$ let $K_I\subset K$ be the combined column space of all physical inputs $B$ with $V(B)$ supported on $I$. This finite collection is fixed before choosing $Y$. For $I=\operatorname{supp}u$, we have $D\subset K_I$ because the physical evaluations of the radial pair are diagonal multiples of $u$. If $D_Mu=0$, decoding $W D_M V(B)=MB$ gives $M K_I=0$. Thus $K_I\ne K$. As in [the faithfulness argument](case18.md), §2, for general $Y$ this can occur only at finitely many $[b]$, with $\dim K_I=3$ and $D=K_I\cap Y$. These finitely many points are fixed before choosing the root line.

A fixed $[b]$ with $q_b\not\equiv0$ is on $L_h$ for at most two values of $h$. Thus on our general root line a zero of $D_Mu$ is possible only when $b\mapsto q_b$ has rank two and only at its common base point $[b_0]=\mathbb P\ker(b\mapsto q_b)$.

At such a zero write $b=b_0+t b_1$. Since $M(0)\ne0$ kills $K_I$ and $Y+K_I=K$, we have $M(0)|_Y\ne0$. Write $M(t)|_Y=s(t)b(t)^t$ with $s(t)$ regular locally. Then

$$
M'(0)|_{D_0}=s(0)b_1^t|_{D_0}\ne0,\qquad
                 D_0=\ker(b_0:Y\to\mathbb C).
$$

A zero of order at least two gives $D_{M'(0)}u(0)+D_{M(0)}u'(0)=0$. The second term vanishes on the support of $u(0)$, so the first vanishes everywhere. Decoding the two radial evaluations now forces $M'(0)D_0=0$, a contradiction. Hence the zero is simple.

The left side in (2) is represented by forms of degree $p+d\ge2$, of degree at most one after cancellation. We must therefore have the single simple zero just described and

$$
\operatorname{rank}(b\mapsto q_b)=2,\qquad p=d=1,\qquad
 \deg [V(z\otimes C_2^{\,t}l_1)]=1.                               \tag{3}
$$

In particular the displayed linear forms on the right do not all vanish at the base point.

## 4. Both multipliers on the same line

At rank two the $q_b$ on this line are all proportional. Thus $h_2$ is also fixed and general, and its root line is the same. Indeed the two generators of the quadratic pencil have no common zero, so the map from $\mathbb P R$ to the pencil assigning the quadratic with that root has degree two. The conclusions of §3 apply with the roots exchanged. Fix both representatives $h_j$. In the affine parameter $b=b_0+t b_1$, choose primitive linear representatives $u_j(t)$, $M_j(t)$ for the directions of $\widehat u_j$, $Q s^*l_j$.

The two $u_j(0)$ are still independent. Put $T=\langle b_0,b_1\rangle\subset Y^*$. The fixed paired input space $F\subset Y\otimes E$ projects injectively to $T^*\otimes E$, since a nonzero pair in the kernel would have joint column rank one. The pair of $u_j(t)$ projects to two $E$-valued rows of degree at most one, with the first plus $t$ times the second identically zero. Thus its projection is $(-t,1)\otimes e_j$ for constant $e_j\in E$. Generic independence implies independence of $e_1,e_2$, proving the assertion.

Likewise $M_j(t)|_Y=s_j(t)(b_0+t b_1)^t$ of degree at most one forces $s_j$ constant. Rescale by constants to make $l_{3-j}(s_j)=1$. Upon normalizing $Q(l_1,l_2)=1$ we have $M_j=Q s^*l_j$ at general $t$.

Write $u_j(t)=\rho_j(t)\widehat u_j(t)$. The matrix $B_{b_0}$ is scalar, since every line is its eigenline, so $C_1(0)=C_2(0)=:C_*$. Differentiating $q_b(h_j)=0$ gives

$$
\gamma_j(\dot b)=\frac{c_j}{t}\,\dot b^t z
                    \qquad(c_j\ne0\text{ constant}).
$$

Indeed the denominator is the derivative of $q_b=t q_{b_1}$ at $h_j$ toward $h_{3-j}$, and the numerator up to sign is $q_{\dot b}(h_j)$. Both roots have the same line and hence the same $z$ up to scale. Combining (1) and the physical decomposition gives

$$
D_{M_i}u_j=
       \frac{c_j\rho_j(t)}{t}\,V(z\otimes C_{3-j}(t)^t l_i)
         +{\bf 1}_{i\ne j}\rho_j(t)\,k(h_j).                     \tag{4}
$$

For $i=j$ the left side has a simple zero, and by (3) the vector multiplying $c_j\rho_j/t$ is nonzero at the base point. Thus each $\rho_j$ has order exactly two at $0$.

## 5. Cancelling the first derivative

Fix $i=1$ in (4). Both $D_{M_1}u_1$ and $D_{M_1}u_2$ vanish at $0$, and both first derivatives are nonzero multiples of the same vector

$$
V(z\otimes C_*^{\,t}l_1).
$$

A nontrivial constant linear combination $u(t)$ therefore makes $D_{M_1(t)}u(t)$ vanish to order at least two. Yet $u(0)\ne0$ by §4, and its physical pair has joint column space $D_0$. The derivative argument in §3 forces $M_1'(0)D_0=0$, contradicting the nonvanishing proved there. This excludes the common image line.

No constancy of square-relation dimension, multiplier-space dimension or operator rank at the base point is assumed.

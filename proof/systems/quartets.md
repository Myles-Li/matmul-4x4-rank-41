# A five-row shortcut for three groups of four

Use the setting of the [simultaneous system](../core/universal-system.md) and the [two-projection reduction](../core/two-projections.md) in the case $s=5$. Write $S\subset O^*\otimes K$ for the two anchors, $L=S^\perp$, and $E=K\oplus\mathbb C$. The simultaneous tensors are

$$
T_C=(C,L_1(C)),\quad C\in Q^\perp\subset\operatorname{Sym}^2 K,
        \qquad Q\ne0 .
$$

Write $\lambda(T_C)$ for their actual words on the 38 active labels. Let $x\odot y=(xy^t+yx^t)/2$.

In any splitting, $\operatorname{rank} L_1|_{Q^\perp}\ge3$. Otherwise choose a seven-space $\mathcal C$ of matrices with $L_1(C)=0$. On a general $Y=\ker y$ at least three dimensions remain supported on $Y$. They give local tensors by the contraction kernel formula. Every nonzero one has rank at least two by [the column test](../pencil/pure.md), since the joint radial columns of the corresponding nonzero word lie in $\operatorname{im}C$. If the dimension were at least four its projectivization would meet the Veronese surface of squares in the projective five-space of symmetric matrices on $Y$. Hence the dimension is three, and at rank two the radial columns span the image. The word identity with $L_1(C)=0$ supplies all the remaining hypotheses of [the seven-space obstruction](seven.md), a contradiction.

Consider a group of four active labels indexed locally by $1,\ldots,4$ with

$$
a_i(M)=c M d_i,\qquad V_i(B)=q_i Bv,\qquad
   c W_i v=1,\qquad c W_jv=0\ \ (j\text{ outside the group}),           \tag{1}
$$

for a basis $d_i$ of $K$ and its dual $q_i$. Require that at least one simultaneous word is nonzero on the group.

**Claim.** There cannot be three such groups with independent $c$'s. In particular this replaces the three-group exclusion in [the pole count](../planes/point-count.md) §2 for the five-row system. At that step the horizontal word belongs to the simultaneous span and has at least 37 nonzero entries, so the nonvanishing requirement is automatic. The line cap used earlier in that count is a separate input.

## 1. Reduced pure points

Call $[x]\in\mathbb P K$ pure if

$$
Q(x^2)=0,\qquad L_1(x^2)=\alpha x.                \tag{2}
$$

The corresponding row $R_{(x,\alpha)}$ has rank at most one on $L_x=\{M\in L:Mx=0\}$, by the physical row inequality applied to
$D_M\lambda(T_{x^2})=V(x\otimes R_{(x,\alpha)}(M))$ there.

In fact (2) has no nonzero projective tangent at any solution. Such a tangent would give (2) over $\mathbb C[\epsilon]/(\epsilon^2)$, with a coordinate of $x$ normalized to 1 and its coordinates generating this algebra. The same word identity on the matrices killing the lifted column allows [the socle calculation](../core/socle-rows.md) §§1–2. It gives zero residue row on $L_x$. But then [the pure tangent lemma](../planes/pure-tangent.md) §1 excludes the tangent, after the change of splitting $L_1(C)\mapsto L_1(C)-C\phi$ with $\phi(x)=\alpha$. Thus the pure set is finite and reduced, possibly empty before imposing (1).

## 2. A diagonal identity for each group

Apply $c\otimes v$ to the simultaneous first lift

$$
WD_M F(a,s)=a\otimes R_s(M)+\psi(Mp(s),a),\quad p(k,t)=k.
$$

When $cM=0$ and $c(a)=0$, it follows that $c\psi(Mp(s),a)v=0$. The images of all such $M$ together span $\ker c$, since the matrix space has dimension at least ten and a fixed two-dimensional image space would allow at most eight. Thus $c\psi(-,-)v$ vanishes on $\ker c\times\ker c$. By the [gauge change](../planes/hyperplane-correction.md) we may set $c\psi(-,-)v=0$ identically. This change preserves the simultaneous word identities by symmetry, and preserves the row on $L_x$ at a pure point. The gauge can be chosen separately for each group.

Now (1) gives $\sum_i(c M d_i) F_i(a,s)=c(a)R_s(M)v$. Taking $c(a)=1$ provides a linear map

$$
R_{(x,\alpha)}(M)v=cM(Ax+\alpha u),\qquad
        A:K\to K,\quad u\in K .
$$

The second word identity, contracted against the same test, gives

$$
\tfrac12\sum_i\lambda_i(T_C)d_i^2
       =\tfrac12(AC+CA^t)+u\odot L_1(C)\qquad(C\in Q^\perp),       \tag{3}
$$

since $cM$ is arbitrary by absence of rank-one anchors. In particular, using $l(x)=L_1(x^2)$ for any linear extension of $L_1$, the tensor

$$
x\odot Ax+u\odot l(x)                      \tag{4}
$$

is diagonal in the $d_i$ basis modulo $Q(x^2)$. Here and below this means each linear test annihilating the diagonal gives a polynomial multiple of $Q(x^2)$, including when $Q$ is a square.

Call a pure point **visible** to this group when $Ax+\alpha u\notin\mathbb C x$. This condition is unchanged by $L_1(C)\mapsto L_1(C)-C\phi,\ A\mapsto A+u\phi$. It is formulated before restriction to $L_x$, so visibility by itself does not assert a nonzero row there.

We prove that each group sees at least four pure points, with at most one pure point invisible to it. First we explain why this suffices. Among three independent $c$'s take two, $c_1,c_2$, whose span $D$ is not the image in $O^*$ of a rank-two anchor combination. Indeed the images of any two distinct rank-two combinations are complementary by full combined support. The projected pencil in $(O^*/D)\otimes K$ is then injective. At a point visible to both groups, the physical rank bound gives a nontrivial linear combination

$$
\sum_{j=1}^2 t_j c_j\otimes(A_jx+\alpha u_j)
                          \in S+O^*\otimes x .
$$

Use the same splitting for both, which is allowed by invariance. The left side is nonzero modulo $O^*\otimes x$ by visibility and independence. Thus the projected pencil has a nonzero member supported on $x$ in $K$. There are at most two such projective $x$'s, by any nonzero quadratic minor. If all minors vanish, the projected pencil has a common line in $K$, since its $O^*/D$ support is full and a pencil of rank-one tensors has a fixed factor. This still gives at most two. Yet the visibility assertion gives at least three common points.

## 3. The size of the support of $u$

We will use an elementary observation. For three independent coordinate forms $X_i$, suppose

$$
X_i p_j+X_j p_i=a_{ij} Q\quad(i\ne j)
$$

with linear forms $p_i$ and scalars $a_{ij}$, writing $Q=Q(x^2)$. Either all $p_i=0$ or, after reordering, $(p_1,p_2,p_3)=a(X_1,X_2,-X_3)$ and $Q$ is proportional to $X_1X_2$. Indeed

$$
2 X_2 X_3 p_1=(a_{12}X_3+a_{13}X_2-a_{23}X_1)Q.
$$

If $a_{12}a_{13}\ne0$, both $X_2,X_3$ divide $Q$, and the formula for $p_2$ also gives $X_1\mid Q$. This is impossible, so at most one $a_{ij}$ is nonzero and solving the equations proves the observation. For four coordinates only the zero solution is possible. A nonzero triple forces all three entries nonzero, and every other triple sharing an entry must also be nonzero. The unique coordinate product proportional to $Q$ cannot be supported in every triple.

Let $h$ be the number of nonzero coordinates of $u$. The case $h=0$ gives $A=0$ by the four-coordinate observation, contradicting nonvanishing in (3). If $h=1$, use coordinates $t,X,Y,Z$ with $u$ the first basis vector. By a splitting change write $Ax=(0,p,q,r)$. The last three components satisfy the observation. After a permutation write $p=aX,\ q=aY,\ r=-aZ$, allowing $a=0$. The off-diagonal conditions give $l_X=-atX,\ l_Y=-atY$ modulo $Q$. Replacing $l$ by $l+atx$ leaves rank at most two on $Q^\perp$, excluded in the introduction.

For $h\ge2$, no coordinate vertex $[d_i]$ is pure. Otherwise (4) there says $Ax+\alpha u\in\mathbb C x$. For a tangent $w$ to the projective quadric at $[x]$, differentiate the off-diagonal tests not involving $i$. With $P=dl_x(w)-\alpha w$, they give

$$
u_jP_k+u_kP_j=0\quad(j,k\ne i,\ j\ne k).
$$

Some $u_j\ne0$ away from $i$, so $P\bmod x$ has image dimension at most one as $w$ varies. The projective quadric tangent has dimension at least two, giving a nonzero tangent to (2), impossible by §1. In particular if a pure point is invisible, (4) forces $Ax+\alpha u=0$, since a nonzero multiple of $x^2$ is diagonal only at a coordinate vertex.

In the remaining cases choose a coordinate $t$ with $t(u)=1$ and take $Ax$ with zero $t$ coordinate. Off-diagonal tests determine $l$ uniquely modulo $Q$ once $A$ is given, since $u\odot w$ diagonal forces $w=0$ for $h\ge3$. For $h=2$ this uniqueness will not be needed.

## 4. Two or three nonzero coordinates

When $h=2$, rescale the diagonal generators so $u=d_1+d_2$. Write

$$
x=t u+X(d_1-d_2)+Yd_3+Zd_4,\qquad Ax=(0,p,q,r)
$$

in these coordinates. Projecting modulo $u$ gives the three-coordinate observation for $X,Y,Z$. If $q=aY,\ r=aZ$ then $l_Y=-atY,\ l_Z=-atZ$ modulo $Q$, again impossible by a splitting change. After interchanging $Y,Z$ if necessary and dividing $A,l$ by the same nonzero scalar, we have

$$
p=X,\quad q=Y,\quad r=-Z,\quad Q\sim XY,\qquad
        l=(X^2,\ell,-tY,tZ)\pmod Q.
$$

Indeed in diagonal tensors the $tt$ and $XX$ entries coincide, and the $tY,tZ$ entries vanish. Rescaling both maps simply rescales $\alpha$. There is at most one invisible point since $\ker A$ has dimension one. On each line $(t,\pm t,0,Z)$, purity is the single equation $\ell=\pm t^2$. Each gives two distinct roots by §1, since a double root would give a tangent. Their intersection is the forbidden vertex $[d_4]$, and neither line contains the kernel of $A$. This proves the required visibility.

When $h=3$, put $u=d_1+d_2+d_3$ and use $t(d_i)=1/3$ for $i=1,2,3$, $t(d_4)=0$. Choose $X,Y$ on the first three coordinates modulo $u$, and $Z$ along $d_4$. Put $Ax=(0,p,q,r)$. Tests $XZ,YZ$ on the projected diagonal vanish. Thus $Xr+Zp,\ Yr+Zq$ are proportional to $Q$, and we may choose $X$ to make the first identically zero. In these coordinates

$$
p=a X,\quad r=-a Z,\quad Z(q-aY)\in\mathbb C Q .
$$

Here $a\ne0$. Otherwise $A$ vanishes on $q=0$, and every point there with $Q=0$ is pure by uniqueness of $l$ in (4). This gives infinitely many points. Divide by $a$ to set $a=1$. Put $b=q-Y$. If $b=0$, $A$ has rank three. If $b\ne0$, then $Q\sim Zb$, so $\ker A\subset\{Q=0\}$ and every nonzero member of this kernel again gives a pure point. Thus in both cases $A$ has rank three, giving at most one invisible point.

For $x=\xi d_i+Z d_4$, $i=1,2,3$, whenever $b(x)=Q(x^2)=0$, we have

$$
Ax=\xi d_i-Zd_4-t(x)u,\qquad l(x)=t(x)x .
$$

The last equality follows by substituting in (4) and using uniqueness. Thus these points are pure. Neither endpoint can occur by §3, so both coefficients are nonzero and the points are visible. If $b=0$ identically, each of the three lines gives two distinct points by §1. Indeed the displayed identities hold on the subscheme cut out on each line by $Q$, using the constant injective off-diagonal map in §3. If $b\ne0$, these lines each give one visible point with $Z\ne0$.

In this last case the whole plane $Z=0$ lies on $Q$, and $l_Z=-tr$ modulo $Q$ by the $tZ$ test. Hence $l$ restricts to a quadratic vector map of that three-space to itself. On its projective plane the condition $l(x)\in\mathbb Cx$ has seven distinct solutions. Here is an elementary count. In the affine space of quadratic vector maps the condition of a zero with deficient differential modulo $x$ is closed, by projectivity of the point variable. Outside it the number of solutions is locally constant by compactness and the implicit function theorem in a projective chart. The complement is path connected, by joining two maps on a complex line avoiding finitely many exceptional parameters. The coordinatewise square has seven simple solutions, obtained by taking nonempty subsets of the coordinates equal to 1 and all others zero. Our map belongs to the complement by §1, since a tangent in the plane is a tangent to (2). At most one of these solutions is invisible. This completes the three-coordinate case.

## 5. Four nonzero coordinates

Rescale the generators and use coordinates $t,X,Y,Z$ in which the four $d_i$ are $(1,\pm1,\pm1,\pm1)$ with sign product $+1$, and $u=(1,0,0,0)$. Indeed after normalizing the four coefficients of $u$ to $1/4$, these specifications agree. Put $Ax=(0,p,q,r)$. Equal diagonal entries give

$$
Xp=Yq=Zr=l_t\pmod Q.
$$

Not all of $Xp,Yq,Zr$ are identical as polynomials. Otherwise divisibility gives $p=q=r=0$ and uniqueness of $l$ would make the whole quadric pure. It follows that $Q$ is proportional to a nonzero difference among those three forms. In particular all nonzero elements of $\ker A$ give pure points by (4), so $\operatorname{rank} A=3$, and at most one pure point is invisible.

There are constants $\alpha_1,\alpha_2,\alpha_3$, not all zero and summing to zero, with

$$
\alpha_1 Xp+\alpha_2 Yq+\alpha_3 Zr=0
$$

identically. If none vanish, the three scaled linear forms have zero $t$ coefficients and a skew-symmetric matrix on $X,Y,Z$, contradicting rank three. Permute to have $Xp=Yq$ identically. Then $p=aY,\ q=aX$ for $a\ne0$, and we can normalize $a=1$. The remaining diagonal tests, equating $tX$ with $YZ$ and cyclically, give

$$
Q\sim XY-Zr,\qquad
      l=(Zr,\ Yr+ZX-tY,\ Xr+ZY-tX,\ X^2+Y^2-tr)\pmod Q.
$$



On each of the four lines

$$
(t,\tau t,\tau Z,Z),\qquad(t,\tau Z,\tau t,Z),
                  \qquad \tau=\pm1,
$$

the equation $r=t$ gives $Q=0,\ l(x)=Zx$, as is seen by substitution. Each line has such a point, unique by finiteness. It is visible since $X,Y$ cannot both vanish there. The only intersections between these four lines are diagonal vertices, excluded by §3. This gives four distinct visible points also in the last case, as required.

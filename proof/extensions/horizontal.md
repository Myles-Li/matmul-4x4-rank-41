# A seven-space when the two defining equations drop rank

Use [the projection-curve notation](projection-curve.md) and [the finite length-twelve scheme](../core/twelve.md). This argument covers $a=1$ and $a=0$ in the six-dimensional case, including a double jump and nonreduced points.

**Proposition.** Suppose the two defining equations of $\mathcal S\subset K\otimes G$ become dependent as forms on $K$ at some $[\delta]\in\mathbb P G$. Choose a nonzero linear combination vanishing there. It has rank one, say $\kappa\otimes\beta$, with $\beta(\delta)=0$. Put $K_1=\ker\kappa$ and

$$
\mathcal S_h=\mathcal S\cap(K_1\otimes G),\qquad
 \mathcal T_h=\mathcal T\cap(\operatorname{Sym}^2 K_1\otimes G).
$$

These spaces have dimensions five and seven. Let $I$ be the combined support of the actual words $\pi(\mathcal T_h)$, and write $R=\{M\in L:a_i(M)=0\ (i\in I)\}$. Then

$$
\dim R\ge2,\qquad R\subset\{x\kappa:x\in P_\kappa\}.
                                                               \tag{1}
$$

Sections 1–4 prove nonvanishing and a necessary condition in dimension one. Section 5 excludes dimension one.

The same conclusions hold for any hyperplane $K_1$ with $\dim\mathcal S_h=5$. In the jump formulation, the combination $\kappa\otimes\beta$ vanishes on $K_1\otimes G$. The other defining form restricts nontrivially there, since otherwise $\mathcal S=K_1\otimes G$, giving $K_\gamma=K_1$ for every $\gamma$. This would violate finiteness of the pure locus, by the two conics on each such plane. Thus the dimension-five condition holds. The proof below uses no simplicity assumption on the jump.

## 1. Eight points on a possibly reducible surface

On $P=\mathbb P K_1\times\mathbb P G$ write $H,h$ for the classes of the two factors and $\mathcal L=\mathcal O_P(2,1)$. The remaining equation on $v\otimes\gamma\in\mathcal S_h$ is one nonzero form $f$ of bidegree $(1,1)$, possibly reducible. The other two equations, on $v^2\otimes\gamma$, have bidegree $(2,1)$ by [the twelve-point calculation](../core/twelve.md). They cut a finite subscheme $Z_h$ on $f=0$ by finiteness of the full scheme. These three equations on $P$ give a complete intersection of length eight since

$$
(H+h)(2H+h)^2=8 H^2 h .
$$

The scalar coordinates of $v^2\otimes\gamma$ are the complete twelve-dimensional space of sections of $\mathcal L$. The linear equations for $\mathcal T_h$ among them are the three products of $f$ by the coordinates of $v$, encoding the contraction condition on $\mathcal S_h$, and the two additional equations.

## 2. Interpolating the whole seven-space

Restriction of $H^0(P,\mathcal L)$ to $Z_h$ has a five-dimensional kernel consisting precisely of the five linear equations just listed. Thus $\dim\mathcal T_h=7$. Moreover the restriction image has codimension one and its annihilating functional is nondegenerate as a pairing on the coordinate algebra, after any trivialization on $Z_h$.

Here are details using the Koszul complex twisted by $\mathcal L$, with line bundles on $P$.

$$
0\longrightarrow\omega_P\longrightarrow
   \mathcal O(-2,-1)\oplus\mathcal O(-1,-1)^2
 \longrightarrow\mathcal O(1,0)\oplus\mathcal O^2
 \longrightarrow\mathcal L\longrightarrow
                      \mathcal L|_{Z_h}\longrightarrow0 .
$$

The bundle after $\omega_P=\mathcal O(-3,-2)$ has no cohomology, and the next two have only sections in degree zero. Thus the kernel is as claimed and the connecting maps carry sections on $Z_h$ modulo global restrictions isomorphically to $H^3(P,\omega_P)=\mathbb C$. By adjunction $\mathcal L|_{Z_h}=\omega_{Z_h}$, and the composed map is the dualizing trace. Indeed the displayed complex is the dual into $\omega_P$ of the untwisted Koszul resolution of $\mathcal O_{Z_h}$, so the composition is dual to restriction of constants. Duality on the finite scheme makes the trace pairing perfect.

Fix a general line $p\subset K_1$. Project the eight points from $[p]$ to the line of planes $D(t)\subset K_1$ through $p$, with affine parameter $t$ finite at all eight points including multiplicities. This projection embeds the finite scheme. The inner coordinates generate its local algebras by [the finite scheme result](../core/twelve.md), which passes to closed subschemes. The algebras are curvilinear, so it suffices to separate distinct points and to preserve the finitely many tangent directions. These are open conditions obtained by avoiding the finitely many secant and tangent lines as centers.

Write $A=\mathbb C[t]/(g)$ for this coordinate ring with $g$ monic of degree eight. In any trivialization, let $Q(t)\in\mathcal T_h\otimes A$ denote the tautological $v^2\otimes\gamma$ on the scheme. Its scalar coordinates span a hyperplane in $A$ by the restriction statement. The functional extracting the coefficient of degree seven in the normal representative modulo $g$ gives a perfect multiplication pairing too, by pairing any nonzero polynomial with the complementary power to its leading degree. Consequently there is a unit $u\in A$ such that the coefficient of degree seven of $uQ$ is zero. This follows by expressing the annihilating functional as coefficient extraction after multiplication by $u$, whose invertibility is equivalent to perfectness.

The degree at most six representative $T(t)$ of $uQ$ therefore has seven independent coefficient vectors, since its scalar coordinates still span seven dimensions modulo $g$. It spans all of $\mathcal T_h$ and is nowhere zero on homogenizing to degree six. Write $D(t)=\ker(y_0+t y_1)$ in $K_1$, for $y_0,y_1$ independent. Then

$$
(y_0+t y_1)T(t)=0.
$$

This polynomial of degree at most seven vanishes modulo $g$. In particular $T(t)$ is supported on $D(t)$ in both symmetric positions.

## 3. The common kernel is radial

Take a general $y\in K^*$, with $Y=\ker y,\ D=Y\cap K_1$. Contraction by $y$ on $\mathcal T_h$ has image in $\mathcal S_h$, so at least two dimensions lie in its kernel. Each nonzero $T$ in this kernel belongs to the local $U_y$ by [the simultaneous system](../core/universal-system.md) §4. Its column support is exactly $D$, since no local tensor is pure in $Y\otimes E_y$.

For $x\in P_y$, the two physical matrices given by

$$
D_{xy}\pi(T)=V\big(T R(xy)\big)
$$

as $x$ runs through a basis have combined column support $D$. Indeed, if a covector $b$ kills both matrices, $R_{bT}(xy)=0$ for all $x\in P_y$. The radial identification of $E_y$ with its space of paired rows is injective, so $bT=0$. Every $M\in R$ kills these matrices by the multiplication formula, since their second-read words are supported in $I$. As $D$ varies, it spans $K_1$, proving the inclusion in (1).

## 4. The rank and the residual degree

Return to the pencil through $p$ from §2. Let $\mathcal B$ have fibers $D(t)$, so $\mathcal B=\mathcal O\oplus\mathcal O(-1)$ with constant line $p$. Let $X$ be the saturated bundle of $X_{D(t)}=\{M\in L:MD(t)=0\}$. As in [the projection-curve calculation](projection-curve.md) §3 it has rank six and degree at least $-4$. We have

$$
H:X\longrightarrow \mathcal B\otimes J\otimes\mathcal O(6),
             \qquad H_t(M)=T(t)R(M).
$$

Here $R(M)$ inside the formula means the family of row maps from the simultaneous system. Its use is distinct from the kernel subspace $R$ in (1). In fact $V H_t(M)=D_M\pi(T(t))$. At a general $t$ the word has support $I$ because these tensors span $\mathcal T_h$. By §3 the generic kernel of $H$ is exactly the fixed subspace $R$.

Let $r=6-\dim R$. At any point of $Z_h$ of length $l$, modulo the $l$-th power of the local parameter, the image of $H$ has complex dimension at most one. Indeed $T(t)=u v^2\otimes\gamma$ there, every local section of $X$ kills $v$, and the [row-module lemma](../core/socle-rows.md) applies on this local Gorenstein algebra. Thus all $r$-minors vanish to order at least $rl-1$ by elementary divisors. Their common vanishing has degree at least $8r-\#\operatorname{supp} Z_h\ge8r-8$.

Factor the map through the bundle $X/(R\otimes\mathcal O)$ of rank $r$, whose determinant has degree at least $-4$. The constant bundle lies in the saturated kernel and is a subbundle since it is already a constant subspace of $L$. An $r$-fold exterior coordinate using $k$ rows off the constant line $p$ has degree at most

$$
4+6r-k.
$$

For $r=6$ one needs $k\ge2$, giving at most 38 against the required 40. This proves $R\ne0$. For $r=5$ one must have $k\le2$ in every nonzero coordinate, since $8r-8=32$. Thus the image at a general point has rank at most two modulo $p\otimes J$ and contains at least three dimensions in $p\otimes J$.

## 5. The common kernel has dimension at least two

We now exclude the case $r=5$, strengthening (1). First we identify the dependence of the interpolated tensor at a fixed plane on the choice of center.

Let $D=\ker y\subset K_1$ be general and put $B_0=K_1^*/\langle y\rangle$. For general $b\in B_0\setminus0$ let $p=\ker b\cap D$, a line in $K_1$. Fix the trivialization of the tautological tensor $Q=v^2\otimes\gamma$ and the dualizing functional $\rho$ of §2 on $Z_h$. Then the value at $D$ of the tensor interpolated along the pencil with center $p$ is proportional to

$$
T_b=\rho\left(\frac{b(v)}{y(v)}Q\right).
                                                               \tag{2}
$$

Indeed use $y+t b$ for the pencil and a lift of $b$ for which the points all have finite parameters $s=-y(v)/b(v)$. The interpolating polynomial is

$$
\rho\left(\frac{g(t)-g(s)}{t-s}Q\right),
$$

where $s$ is in the coordinate algebra and $t$ is an indeterminate. This formula equals the representative used in §2. For coefficient extraction in degree seven in the $s$-variable, the divided difference sends the constant $1$ to $1$. Multiplication of its input by $s$ is the same as multiplication of its output by $t$ modulo $g(t)$, since $g(s)=0$. Thus it sends every input to its normal representative. Replacing extraction by $\rho$ inserts the unit $u$ of §2. Setting $t=0$ proves (2), up to the nonzero scalar $g(0)$.

We have $\rho(Q)=0$, so (2) is well-defined on $B_0$, and $d T_b=b T_d$ for all $b,d\in B_0$ by symmetry of the integrand. Here both contractions make sense since $y T_b=0$, as seen for general $b$ from §2 and then for all $b$ by linearity. For general $b$ put

$$
M_b:X_D\longrightarrow J,\qquad M_b(M)=R_{b T_b}(M).
$$

This is precisely the row of $T_b R(M)$ modulo $p$. By §4 its rank is at most two. In fact its general rank is two. Otherwise all $M_b$ have rank at most one. Its polarized form $M_{b,d}:M\mapsto R_{d T_b}(M)$ then has rank at most two by taking the difference of $M_{b+d}$ and $M_{b-d}$. With independent $b,d$, the two rows $M_b,M_{b,d}$ would give total rank at most three, whereas the general rank is five.

Hence along the pencil through a general $p$ at least one exterior coordinate with $k=2$ in §4 is nonzero. Its upper degree is 32, which equals the lower bound $8r-8$. This forces eight distinct reduced points $v_i^2\otimes\gamma_i$, and at each the image of the corresponding specialization of $H$ is nonzero. Otherwise the lower bound would increase by at least one. At a pure point we consequently have

$$
R_{v_i\otimes\gamma_i}(L_{v_i})=\langle j_i\rangle,
                                  \qquad j_i\ne0 ,
$$

using the row-module lemma. The $j_i$ are fixed independently of $p$.

All exterior coordinates with $k=2$ are proportional as scalar polynomials on the pencil, since they have common zeros of total multiplicity 32. Their projective tuple describes the tensor product of the third exterior power of the intersection with $p\otimes J$ and the second exterior power of the image modulo $p\otimes J$. In particular that projected image is a fixed two-space $J_p\subset J$ as $D$ varies along the pencil. The entire map after projection to $D/p$ takes values in this space, also at the specializations, by closedness. Each such specialization contains $v_i\otimes j_i$ before projection, up to a nonzero scalar. Since $p\ne\langle v_i\rangle$, we have $j_i\in J_p$ for every $i$.

If the $j_i$ span a plane, then $J_p$ is this same plane independently of $p$. At a fixed general $D$ all the $M_b$ have image in that plane, and so do all the polarizations $M_{b,d}$. This contradicts rank five.

It remains that the $j_i$ span one line $\langle j\rangle$. Take the set of labels with nonzero second read on $K_1\otimes j$. Their first forms on $L$ have rank at least ten, since they recover the restriction $M|_{K_1}$, of rank at least $12-2=10$ as a map on the first space. Select ten independent first forms among them.

A nonzero linear form on $K_1$ vanishes at at most three of the eight points, with one possible exception. Indeed on the corresponding projective line times $\mathbb P G$, if $f$ is nonzero then its intersection with a general combination of the two other equations has length three by bidegrees. There is no common component for such a combination by finiteness of $Z_h$. If $f$ vanishes identically on that product, the two remaining equations have intersection length four there. This happens for at most one line $\mathbb P U$, since $f\ne0$. When such a line exists, require one of the selected first forms to have a second read detecting $U\otimes j$. This is possible since $V$ is injective and every active first read is nonzero on $L$, so that label can be extended to ten independent first forms within the indicated set.

Each selected label thus detects at least four of the eight inputs, and at least one detects five or more. Conversely at a fixed $i$ all detecting labels have first-read rank at most five on $L$. To see this, on $L_{v_i}$ the word equation is $D_M\pi(v_i^2\otimes\gamma_i)=V(v_i\otimes j)\ell_i(M)$ with $\ell_i\ne0$. Thus each detecting first read is proportional to $\ell_i$ there, and $L_{v_i}$ has codimension four. The incidence count now gives $10\cdot4+1\le8\cdot5$, impossible. This completes the proof that $\dim R\ge2$.

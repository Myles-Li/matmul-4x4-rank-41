# At least two pure points in the five-dimensional system

Work in the complex forty-term problem, with the notation and hypotheses of [the simultaneous system](../core/universal-system.md) and [the reduction to two projections](../core/two-projections.md). This note concerns $s=5$. Put

$$
\mathcal S=K\oplus\mathbb C\eta,\qquad
 \mathcal T=\{T_C=(C,L(C)):C\in Q^\perp\subset\operatorname{Sym}^2 K\}
                      \subset K\otimes\mathcal S .
$$

Here $Q\ne0$ is a quadratic form. The notation $L(C)$ for the extra column is unrelated to the fourteen-space $L$ of first matrices. A pure point is a line $[z]\in\mathbb P K$ with $Q(z^2)=0,\ L(z^2)\in\mathbb C z$.

**Theorem.** There must be at least two distinct pure points. The following bounds also apply with more points. Each pure point contributes either a single vertical line of word degree one or a single smooth horizontal point, with no multiplicity. If an irreducible horizontal component of plane degree $a$ contains no such points, or just one, its word degree $b$ satisfies

$$
\begin{array}{c|rrrr}
 a&1&2&3&4\\\hline
 \text{none}&2&4&7&9\\
 \text{at most one}&3&5&8&10
\end{array}
\quad\text{(upper bounds).}
$$

Beyond the previous degree arguments, we use a gain from exterior squares along nonlinear plane curves and sharper costs for the polar directions. No generic smoothness or irreducibility of the whole plane quartic is assumed.

## 1. Locating the exceptional words

The projection $\pi:\mathcal T\to\mathbb C^{38}$ is injective. Indeed if $\pi(T_C)=0$, then $s=yT_C$ kills $P_y$ at general $y$, by the word identity on radial matrices. If $C$ has rank at least two, take a general incident pair $w,y$ with $wCy=0$. Both parameters are general separately by irreducibility of the bilinear equation. Then $s\ne0$ lies in $E_w$, and is injective on $O$ by [radial evaluation](../planes/radial-kernel.md) §1. For rank one $C$, the same argument with the conclusions below applies, or one may argue directly as follows. Write $T_C=(z^2,l)$. If $l$ is independent of $z$, $yT_C=y(z)(z,0)+y(l)\eta$ varies on that projective line. At $y(z)=0$ with $y(l)\ne0$, choose a nonzero $x\in P_y$. The word identity gives $\eta(x)=0$, impossible since $\eta$ belongs to every ordinary $E_w$. If $l$ is proportional to $z$, then $T_C=z\otimes s_*$ and $s_*(Mz)=0$ on $L$, impossible by surjectivity of evaluation.

In fact every nonzero $s=(z,\alpha)\in\mathcal S\subset\operatorname{Hom}(O,\mathbb C^{38}/V)$ has rank at least three. This is automatic for $z=0$. If $s(a)=0$ for $a\ne0$, write $F(a,s)=V(B)$. The simultaneous identity gives $MB=a\otimes R_s(M)$ on $L_z=\{M\in L:Mz=0\}$. Every column off $z$ has evaluation rank at least two on this ten-space. Hence $B$ has columns on $z$ and $R_s|_{L_z}=0$. Use the gauge of [the hyperplane calculation](../planes/hyperplane-correction.md) to make $R_s=0$ on $L$. For each $a\in\ker s$ the corrected $\psi(x,a)$ is $x\otimes j_a$ for some $j_a$, since the corrected physical matrix still has columns on $z$. If the kernel contains a plane, symmetry forces $j_a=0$ throughout that plane, contradicting §4 of that calculation.

Use [the plane through a general point](../planes/point-plane.md), with $k$ fixed general in $K$, and an ordinary general baseline as there. Its parameter is a plane $D\subset K,\ k\in D$. The kernel at each point of the quartic is precisely the subspace of $\mathcal T$ supported on $D$ in its first factor, or equivalently $C\in\operatorname{Sym}^2 D,\ L(C)\in D$. Indeed on the baseline the contraction descriptions of $U_y,E_y$ hold everywhere by [the simultaneous system](../core/universal-system.md) §§4–5 and the equality of saturated bundles. The second contraction in the plane calculation is an actual contraction on these bundles, by extension from the ordinary flags. The same description holds for lifts to dual numbers by equality of the bundle maps. Put $X=X_D=\{M\in L:MD=0\}$, of dimension six. For such a tensor $T$ with word $u$, its physical lift is

$$
H_T(M)=T R(M),\qquad D_M u=V H_T(M)\qquad(M\in X).
$$


At general $k$, the noninjective lifts must have column support on a fixed line $z$. Indeed for each support $I$ of $u$, the span of all columns of physical inputs with second reads supported in $I$ is fixed, and is proper if $H_T$ has a kernel, by multiplication at a nonzero member of that kernel. Thus it cannot contain $k$, so its intersection with $D$ has dimension at most one. In fact that fixed span has dimension at most two, since the same nonzero kernel member also kills $k$.

By [two tangents](../planes/two-tangents.md) §4, any noninjective case must occur on $D=\langle k,z\rangle$ for $z$ from a finite list independent of $k$. To recall why, at any good radial direction through $D$ a nonzero lift must use both columns by the no-pure-pair theorem. A whole projective line of bad radial directions belongs to a fixed proper closed subset of the dual projective three-space. Components of the family of such lines that yield any planes through general $k$ have dimension at least two, and are the lines in plane components, by the tangent-plane argument there. Now an at-most-two-dimensional fixed span as above meets $\langle k,z\rangle$ only on $z$ at general $k$. This proves the asserted support condition also when the lift is nonzero.

Write $T=z\otimes s_1+k\otimes s_2$. Put $R_0=\ker(a_I|_{L_z})$, $q=\dim R_0 k$, $r=\operatorname{rank}H_T$. We have $r\le1$ by [the exceptional-line lemma](../core/exceptional-line.md). Since $R_0\cap X=\ker H_T$,

$$
6-r+q=\dim R_0\le3q.
$$

The inequality follows by evaluating on three general $k$'s modulo $z$, since $R_0$ comes from a finite list. Hence $q\ge3$. The simultaneous word identity on $R_0$, modulo $V$, gives $s_2(R_0 k)=0$. By the rank bound for $s_2$, we get $s_2=0$. Symmetry now makes $T$ the tensor of a pure point $z$.

Conversely every pure point lies on the quartic via $D=\langle k,z\rangle$. Its word is nonzero and belongs to the kernel, and its row rank on $L_z$ is zero or one by [the row-module lemma](../core/socle-rows.md). This rank, called $p$, stays the same on $X_D$ for general $k$ since two such six-spaces span $L_z$. There are only finitely many pure points, since otherwise a general hyperplane would meet them and yield a forbidden local pure word. The planes $\langle k,z\rangle$ are pairwise distinct. Thus these are exactly the noninjective lifts and there is only one such projective word at each exceptional plane.

## 2. Every exceptional word is simple on its incidence curve

For $p=1$ apply [the local first variation](local-jets.md) §§1–4. The assumptions on the core hold because on $L_z$ the equation for $u$ is

$$
D_Mu=V(z\otimes j)\ell(M)
$$

for $j\ne0,\ \ell\ne0$. This gives precisely the normalized core coordinates on the detecting labels, plus possible coordinates with $a_i|_{L_z}=0$. By §1 the only noninjective kernel words are multiples of $u$. This also suffices in place of the fixed-space assumption made in that note, since the proof uses only uniqueness of this noninjective line. Alternatively any member of $P(z)\cap U_y$ there has a lift on $L_z$ with columns on $z$, by the exchange identity and evaluation rank at least two modulo $z$, as explained below.

Indeed for one column, writing its lift modulo $z$ as $B:L_z\to K/z$, we have $M B(N)=N B(M)$ for $M,N\in L_z$. If $\operatorname{rank} B=q>0$, then $\ker B$ kills $\operatorname{im} B$, impossible since $10-q>4(3-q)$. In particular such a word at the selected flag would furnish a noninjective kernel word.

For $p=0$, use the same local argument in setting zero. We spell out the visibility step. The support of $u$ is contained in $I_0$, the labels whose first forms on $L$ have the form $c_i(Mz)$. On that support the $c_i$ span at least three dimensions by [the hyperplane calculation](../planes/hyperplane-correction.md) §5. This also follows from the rank of $s_1$ in §1, since $s_1(a)=[D_Mu]$ for $Mz=a$.

Consider any first variation lifting $u$ over $D_\epsilon=\langle k,z+\epsilon w\rangle$, where $w\ne0\bmod D$. For $M\in X$, its physical derivative $B(M)\in D\otimes J$ satisfies

$$
V B(M)=D_M\dot u+D_{\dot M}u,\qquad
                       \dot Mz=-Mw,\quad \dot Mk=0 .
$$

Suppose $B(X)=z\otimes H_0$. All labels detecting $z\otimes H_0$ have first restrictions on $X$ in the span of the component forms of $B$, because those inside $I_0$ vanish on $X$, and outside $I_0$ the last term is zero. Thus by [the strengthened row inequality](local-jets.md) §2, (4), $\dim H_0\le1$. On $\ker B$ all $c_i(Mw)$ on the support of $u$ vanish. Therefore $\dim(\ker B)w\le1$, so at least four dimensions of $\ker B$ kill the hyperplane $D+\langle w\rangle$. This requires the full radial four-space there to belong to $L$, impossible since no joint zero of the anchors annihilates the general $k$. Thus every such variation is visible, meaning the projection of $B$ onto $(D/z)\otimes J$ is nonzero.

In both settings the projected maps of the visible variations lie on a single line by [the local first variation](local-jets.md) §1, and a visible lift is injective after the indicated restriction and quotient. The same assertion applies to actual kernel members, which correspond to zero displacement. An invisible actual kernel member has rank at most one by §2 there for $p=1$, or has all columns on $z$ directly for $p=0$. Thus it lies on the pure line found in §1. In particular the kernel has dimension at most two. At every other point the kernel has dimension at most one by [two tangents](../planes/two-tangents.md), as every combination would be injective. The family to which this argument is applied has dimension at least two because its incidence covers general $k$.

We recall the two possibilities at the exceptional tensor.

* In corank one the quartic is smooth. Otherwise the pure word lifts to two independent tangent directions after eliminating a unit three-minor. Their visible projections could be canceled, an impossibility. Along the smooth branch, dividing the lift on the kernel at its center by a local parameter gives an injection modulo its original image, by visibility and [the local first variation](local-jets.md) §1. The six elementary divisor orders are $1^6$ for $p=0$ and $0,1^5$ for $p=1$.
* In corank two a second kernel member is visible. Any lift of the pure word in a nonzero plane direction could subtract that member to become invisible, again impossible. After eliminating a unit two-minor, the two remaining plane directions therefore give an invertible differential in the two incidence equations at the pure word. The incidence is smooth there and already contains the vertical line. This line consequently has multiplicity one, and no horizontal branch passes through that word.

The incidence is thus a curve of the expected dimension, including at the exceptional points. The Chern-class count of [the plane calculation](../planes/point-plane.md) §3 with $d=5$ gives total plane and word degrees

$$
(4,11).                              \tag{3}
$$

Each vertical component contributes $(0,1)$. Below $C$ denotes the normalization of a horizontal irreducible component, of plane and word degrees $a,b$. It maps birationally onto its reduced plane curve by the generic kernel dimension. Write $n_0,n_1$ for the counts of its smooth exceptional words of the two types. These points have multiplicity one even in the entire incidence.

## 3. Three-row components

Use the bundles and notation of [the row calculation](../planes/point-rows.md), writing $H,\xi$ also for the two divisor classes on $C$. In particular $\deg X=-4a$, and $D$ is the rank-two plane bundle containing the constant line $k$. Suppose the physical image has generic row span of dimension three. Let $J_3\subset J\otimes\mathcal O_C$ be the saturated row bundle of degree $-r$. The map $X\to D\otimes J_3(\xi)$ is generically an isomorphism. By §2 its torsion cokernel has length

$$
a+6b-2r=6n_0+5n_1 .
$$

Let $X'\subset X$ be the inverse image of $k\otimes J_3(\xi)$. Its image there is precisely this bundle twisted down by the $n_0+n_1$ points. For $p=0$ this follows immediately from the orders $1^6$. For $p=1$ the image contains the parameter times the whole six-space bundle, and its nonzero residue has column $z$, independent of $k$. Hence

$$
-\deg X'=r-3b+3(n_0+n_1)=(a+n_1)/2 .            \tag{4}
$$


For $a\ge2$, the planes on the curve span $K$, so $X'$ has no nonzero constant sections. As in §1 of the row calculation, the negative degree of a subbundle of a trivial bundle without a constant section is at least its rank. Thus $n_1\ge6-a$.

For $a=1$, the planes of the component are precisely the pencil through $k$ in some hyperplane $Y=\ker y$. Equation (4) requires $n_1$ odd. If $n_1=1$, the rank-three subbundle $X'$ has degree $-1$, so has at least two constant sections by splitting on the projective line. They kill $Y$, hence are radial matrices $xy,\ x\in P_y$, and their images under the physical lift have columns on $k$.

Here and below a statement on general components for general $k$ can be tested on a general plane first. We make this convention precise. The planes supporting a tensor are a fixed closed locus in $\operatorname{Gr}(2,K)$ by the kernel description in §1. Each three-dimensional component has irreducible incidence with $k\in\mathbb P D$, of dimension four. Components giving curves at general $k$ dominate the space of $k$'s. Any fixed proper sublocus of such an incidence has fibers of dimension at most zero at general $k$. Consequently any constructible condition occurring generically on such a curve for general $k$ holds for general pairs $(D,k)$ on the corresponding incidence. Equivalently one can use the geometric generic fiber and take the orbit of a component under the automorphisms of the algebraic closure of the function field. The entire support locus is proper by the nonzero quartic. Its three-dimensional components also have general planes admitting a good radial parameter. The family of lines contained entirely in the bad parameter locus has dimension at most two. These observations justify changing the order of general choices throughout.

Fix a general $D$ and vary the line $k\subset D$. For the pencil above the corresponding $y$'s are in the line $\mathbb P(D^\perp)$. If they vary, some are good parameters, so $\dim P_y=2$. Then the whole pair of radial inputs at a good parameter gives physical columns only on $k$, violating the no-pure-pair theorem for the unique word at $D$. If the $y$'s are constant, choose two different $k$'s giving the same $y$. The two pairs of radial inputs map to disjoint image lines in their column factor, so together require at least four dimensions, impossible since $\dim P_y\le3$. In case of several choices it suffices to make the same comparison on any one dominating irreducible family. Thus $n_1\ge3$ when $a=1$.

In particular only four-row components need be considered when there is at most one pure point.

## 4. Four rows and the exterior-square gain

Suppose the generic row span has dimension four. Write $I$ for the general support of the word on the component. When the squares on $I$ fail to span $\operatorname{Sym}^2 X^*$, use [the square-divisor calculation](../quadrics/square-divisor.md) and the five-dimensional exclusions for [the Schubert case](../quadrics/schubert5.md), [rank two](../quadrics/schubert-pair.md), [its radial estimate](../quadrics/radial12.md), [rank three](../quadrics/schubert-three.md), and [the conic case](../quadrics/normal-conic.md). They give $b\le2$ on the horizontal component, independently of bad points. In using the divisor calculation, the family of planes has dimension three and the family of incident radial directions dominates the dual projective space. Indeed for the latter assertion a general plane in the family has good radial directions, and at each good direction the planes form at most a curve by the nonzero quartic.

Now assume the full square rank 21. The output map $W_I$ has rank sixteen by the mixed word identity and the total row span. Thus $|I|=37$ or $38$. Let $B$ be the quotient of the trivial label bundle on $I$ by the saturated image of the squares, and

$$
A=W_I\operatorname{diag}(u|_I):
                   B\longrightarrow O\otimes J\otimes\mathcal O_C(\xi).
$$

Set $\rho=\operatorname{length}\operatorname{coker} A$. We have $\deg B\le28a$ as in [the row calculation](../planes/point-rows.md) §2. With 37 labels this gives

$$
16b\le28a+\rho .                      \tag{5}
$$


For 38 labels that calculation gives a generically nonzero adjugate map

$$
\mathcal O_C^I\otimes\bigwedge^2 X^*
                  \longrightarrow(\ker A)(4\xi).
$$

The target is a line bundle. The map vanishes to order at least three and two respectively at those exceptional words of types zero and one on this component, by the orders of the three-minors of the projected lift in the adjugate formula. In fact for $a\ge2$ we gain at least two more degrees. Every line subbundle of $\bigwedge^2 X$ has degree at most $-2$. To check this, the inclusion in $\bigwedge^2(O\otimes D^\perp)$ has summands with fixed factors tensored by $\bigwedge^2D^\perp$ and $\operatorname{Sym}^2D^\perp$. The first has degree $-a$. A line in the second carrying a generically nonsingular quadratic has degree at most $-a$ by taking determinants. If its quadratic has rank one, the line lies in the square of a line subbundle of $D^\perp$. That subbundle has strictly negative degree since the planes of a nonlinear component span $K$. Taking any nonzero component proves the claim. By duality, after removal of the specified zeros the target of the adjugate still has degree at least two. For $a=1$ use global generation as before. Thus

$$
12b\le28a+\rho-3n_0-2n_1-\epsilon_a,\qquad
             \epsilon_1=0,\quad \epsilon_a=2\quad(a\ge2).           \tag{6}
$$


## 5. The polar terms

Use [the local cost calculation](local-jets.md) §5. A point of type zero has output rank at least two on its degree-zero support, since the corrected $\psi$ there has its image in this output span by [the hyperplane calculation](../planes/hyperplane-correction.md) §§1–3. A point of type one has rank at least four since it supports $V(z\otimes j)$. Thus

$$
\rho\le 14n_0+12n_1+\sum_v\rho_v .             \tag{7}
$$

Here the sum counts ordinary polar contributions, including any remaining contributions after the first layer at an exceptional word. Explicitly, use the supports $I_l$ of coordinates vanishing to order at most $l$. The local cokernel length is $\sum_{l\ge0}(16-\operatorname{rank}W_{I_l})$. After the possible layer $l=0$ paid for separately in (7), each remaining deficient layer supports the whole saturated six-space of physical lifts on $D$. Thus its output rank is fifteen and the missing test is $c\otimes v$. This uses the pole argument in [the point count](../planes/point-count.md) §1, since all labels outside this support kill the six-space, which in the deficient case has shape $D\otimes J_3$. The row normal $v$ is determined by the support, so generality of $k$ can be used at every such point. For each $v$ there is only one test line $c$, and the group

$$
G_v=\{i:c W_i v\ne0\}
$$

has four or five labels, with $V_i(B)=q_i Bv$ there. There are at most two such directions by §§1–2 of the point count. Every coordinate $u_i$ with $i\in I\cap G_v$ vanishes on a divisor of degree at least $\rho_v$ common to those coordinates, since each paid layer omits $G_v$. This intersection is nonempty by full rank of $W_I$. In particular $\rho_v\le b$.

We need two refinements for 38 labels.

**One direction.** For $a\ge2$, in fact $\rho_v\le b-1$. Otherwise all the $u_i$, $i\in G_v$, are constant multiples of a common section of degree $b$, having a common zero divisor of degree $b$. The $q_i$'s on this group span $K^*$ by the product test $c M B v$, since $c L=K^*$. At all general points of this branch, scale the word to make the group coordinates constant. The equations

$$
q_i H_T(M)v=u_i a_i(M)\qquad (M\in X_D)
$$

then give a single linear map $P:L\to K$ with $H_T(M)v=P(M)$ on $X_D$, by using any four independent $q_i$.

At a general $[y]$ annihilating $k$, there are at least two distinct planes from the ordinary part of this nonlinear plane curve contained in $\ker y$, by intersection with a general line. For $xy\in L$, the vector $P(xy)$ must lie in their intersection $k$. These $xy$ span $L_k$. Indeed the two anchors restricted to $k^\perp$ still have minimum rank at least two as maps to $O^*$, since $k$ avoids the column supports in $K$ of the finitely many rank-two members. The general rank is at least three since $k$ also avoids the $K$-support of one fixed member of rank at least three if its rank is three. Thus the restricted anchor values are dependent at most at finitely many $[y]$ in the projective plane. A linear map whose values everywhere generally belong to their span must be a constant linear combination: its rational homogeneous coefficients of degree zero have no pole divisor, by solving with the two-minors. This proves the spanning assertion.

Consequently $H_T(X_D)v\subseteq k$ on that component. By the change of general choices explained in §3 we can fix a general $D$ and vary $k\subset D$, keeping $v$ on a fixed line by the finite list of groups. The projective tensor at that $D$ is unique. Therefore $H_T(X_D)v=0$, contradicting four rows.

**Two directions.** In this case both groups have four members. Use the four cubic coordinates on the plane from [the point count](../planes/point-count.md) §3. For each group they have three reduced noncollinear base points. On the normalization their common vanishing at each of the three points has total order equal to the multiplicity of the reduced plane curve there, since the base ideal is the maximal ideal and the minimum order on each branch equals the order of a general linear form. When $a\ge2$, the line joining any two base points does not contain the curve. Thus the sum of their two multiplicities is at most $a$ by Bézout, so the sum of all three is at most $\lfloor3a/2\rfloor$. For $a=1$ at most two base points lie on the line. The moving degree of this cubic map is therefore at least

$$
e_1=1,\qquad e_a=\lceil3a/2\rceil\quad(a\ge2).
$$

Hence each group satisfies $\rho_v\le b-e_a$.

## 6. Summing the degrees

Put $n=n_0+n_1$. Equations (5)–(7) give the following bounds, including multiple exceptional points if the general image has four rows and the supported square rank is 21.

$$
\begin{array}{ll}
 |I|=37 & 14b\le28a+14n_0+12n_1,\\
 |I|=38,\quad T=28a+11n_0+10n_1-\epsilon_a&
 \begin{cases}
       12b\le T & \text{no polar direction},\\
       11b\le T-\mathbf1_{a\ge2}&\text{one direction},\\
       10b\le T-2e_a&\text{two directions}.
 \end{cases}
\end{array}
$$

Taking integer parts at $n=0,1$ gives the table at the start. The alternatives of §3 and the deficient-square case do not increase those bounds. The first row of the table has the numerical form $2a+\mathbf1_{a\ge3}$, and the second adds just one. In a sum of positive plane degrees four, counted with multiplicity, at most one summand can have degree at least three. Therefore if there are no pure points the total word degree is at most nine. With one pure point we gain at most one, either as a vertical line or on a single horizontal component of multiplicity one. In both cases the total is less than eleven, contradicting (3).

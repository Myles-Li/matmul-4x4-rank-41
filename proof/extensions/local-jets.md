# Visible directions in the first variation at an exceptional point

Work with [the exceptional-line lemma](../core/exceptional-line.md) and [the fixed space](../core/exceptional-fixed.md). The two arguments below are local to the point $D=\langle z,k\rangle$, where $z$ is fixed and $k$ is general in $K$. As in those notes write $X=\{M\in L:MD=0\}$, $L_z=\{M\in L:Mz=0\}$. We work at a general point of the corresponding plane of $D$'s. In particular, the support of a section, or the support of a combination chosen over the algebraic closure of the function field, may be held fixed during variation of $k$.

There are two possible settings for this argument.

* In setting zero put $p=0,\ H=0,\ L'=L_z$.
* In setting one take a fixed $0\ne j\in J$ such that the active support $I_1$ of $V(z\otimes j)$ has all its first restrictions on $L_z$ nonzero multiples of a single nonzero functional $\ell$. Put $p=1,\ H=\langle j\rangle,\ L'=L_z\cap\ker\ell$. Write
  
$$
a_i(M)=\gamma_i\ell(M)+c_i(Mz) \quad(i\in I_1)
$$

  on $L$, where a fixed extension of $\ell$ has been chosen and $\gamma_i\ne0$. Define $u_*$ on $I_1$ by $(u_*)_i=V_i(z\otimes j)/\gamma_i$ and zero elsewhere.

In either setting let $I_0$ consist of all the pure labels, meaning $a_i(M)=c_i(Mz)$ on $L$. Let $I_s=I_0\cup I_1$ with $I_1=\varnothing$ in setting zero. Put $N=L'\cap X$, of dimension $6-p$. Indeed in setting one a fixed nonzero $\ell$ cannot vanish on $X$ for general $k$, since the sum of two such general $X$'s is $L_z$, as in [the exceptional-line lemma](../core/exceptional-line.md) §3. Thus $L'\to O,\ M\mapsto Mk$ is surjective. We also have

$$
D_T|_{I_s}=0 \quad(T\in L').
$$


## 1. A single visible direction

Consider any family of pairs $v\in\mathbb C^{38}$, $B:N\to D\otimes J$ satisfying

$$
V_i B(M)=a_i(M)v_i
                    \quad(M\in N,\ i\notin I_s).                   \tag{1}
$$

Then the projections of all the $B$'s to $(D/z)\otimes J$ span at most **one** dimension in $\operatorname{Hom}(N,(D/z)\otimes J)$.

To see this, call a pair visible if this projection is nonzero. On $L'$ equation (1) gives

$$
W D_T D_M v=T B(M)
                            \quad(T\in L',\ M\in N).               \tag{2}
$$

In a visible pair, the first forms on the support of $v$ outside $I_s$ separate $L'$. Indeed their fixed common kernel in $L'$ kills $k$ by (2), so is zero by generality of $k$. Consequently $B$ followed by projection to

$$
C=(D\otimes J)/(z\otimes H)
$$

is injective, since all second reads outside $I_s$ kill $z\otimes H$. This holds for every visible pair, including arbitrary linear combinations of pairs at the geometric generic point.

Suppose two projected maps were independent. Write $B_1,B_2$ also for their maps to $C$. Every nontrivial combination would then be injective. Their image intersection $T_0$ has dimension $t\ge 2(6-p)-(8-p)=4-p$. Take the inverse maps $P,Q:T_0\to N$ so that $B_1P=B_2Q$. No nontrivial combination of $P,Q$ has a kernel. Thus

$$
\dim(PT'+QT')\ge\dim T'+1
                          \quad(0\ne T'\subset T_0).              \tag{3}
$$

Otherwise $PT'=QT'$, giving a singular pencil member over the algebraically closed field. For $s,t'\in T_0$ put

$$
R_{s,t'}=P s\odot Q t'-P t'\odot Q s
                                           \in\operatorname{Sym}^2 N .
$$

These quadrics vanish on every $a_i|_N$ belonging to the union of the two supports. Indeed inside $I_s$ the first restrictions vanish, and outside $I_s$ equation (1) makes $a_iP,a_iQ$ dependent when at least one $v$ coordinate is nonzero.

Now vary $k$ in any direction $w\bmod D$. The pairs can be extended rationally in $k$ on a smooth open set, by solving linear equations, and the support can be fixed there. Extend $M\in N$ with $\dot M\in L'$ and $\dot M k=-Mw$. Using $W D_M^2 v=0$ and (2) we obtain

$$
W D_M^2 \dot v=2 Mw\otimes B_k(M)
$$

where $B_k$ is the coefficient of $k$ in $B$. Pairing with each $R=R_{s,t'}$ kills the left hand side. Thus for both maps $B_i$, all $a\in N^*$ satisfy $B_i(Ra)\in(z\otimes J)/(z\otimes H)$. Here we used all $w$ and all output linear forms, which together give all evaluations on the actual matrix space $N$.

For some $a\in N^*$ the two forms $aP,aQ$ are independent. Otherwise the space of these pairs has rank at most one everywhere. It would have either a common row relation or a common image line, impossible by injectivity of every combination and $t\ge3$. Choose $s,t'$ yielding the two coordinate vectors and put $T'=\ker(aP)\cap\ker(aQ)$. The span $Z_a$ of all $R a$ contains $PT'+QT'$ and has one further direction not killed by $a$. By (3) this gives $\dim Z_a\ge t\ge4-p$. But all combinations of $B_i$ inject this space into a space of dimension $4-p$, impossible. This proves the claim. The argument is a restriction of [the two-tangent lemma](../planes/two-tangents.md), using the fixed hyperplane $\ker\ell$ and quotient by $z\otimes H$ when $p=1$.

## 2. Invisible lifts in setting one

We use the following version of the rank bound in [the exceptional-line lemma](../core/exceptional-line.md) §§2–4. For a row subspace $J'$ of dimension $r\ge2$, let $I$ be the active support of $V(z\otimes J')$. Then

$$
\operatorname{rank}a_I|_X>r.                \tag{4}
$$

Here the row space may depend on general $k$. To check the slight strengthening, in the notation there put $g=\operatorname{rank}a_I|_{L_z}$, $R=\ker a_I|_{L_z}$, $q=\dim Rk$. Assuming rank at most $r$ gives $q\le4+r-g$. For $r=4$ any $g\le3$ is already impossible. The outside length is at most $22-g$, and the lower bounds for $10-g$ dimensions at $g=0,1,2,3$ are respectively $28,25,24,22$ by [the row estimates](../pencil/rows.md), §1. For $g=4,5$ use §2 there, also independent of equality. At $g=6$, $q\le2$ and dimension four excludes $q\le1$. At $g=7$ one still has $q=1$. Higher $g$ is impossible as there. For $r=2,3$, the physical row-plane inequality still gives $g>r$. Every reduction of $q$ below $4+r-g$ is impossible by §1 there, except that for $r=3,g=4$ one could have $q=2$. In that case the images lie in a fixed plane, so in particular in a fixed hyperplane, and the fixed-hyperplane proof in §3 still applies. The counting proofs require only that nonzero first restrictions used as pivots have nonzero second restrictions on $z\otimes J'$. This holds by definition of $I$, even if some further labels in $I$ have vanishing first restrictions. Such labels are retained throughout.

Suppose now $p=1$, and (1) holds with the more specific equations on the core

$$
V_i B(M)=- (u_*)_i c_i(Mw)+V_i(z\otimes j)\,\theta(M)
                    \quad(i\in I_1,\ M\in N),                      \tag{5}
$$

where $w\in K/D$ and $\theta\in N^*$. If $B$ is invisible, write $B(N)=z\otimes J_0$ and $J'=J_0+\langle j\rangle$. For $I=\operatorname{supp}V(z\otimes J')$ the rank of $a_I$ on $N$ is at most $\dim J'-1$, since the labels in $I_s$ vanish there and outside $I_s$ the second reads kill $z\otimes j$ and satisfy (1). Thus $\operatorname{rank}a_I|_X\le\dim J'$, forcing $J'=\langle j\rangle$ by (4). By (5) all the values

$$
(c_i/\gamma_i)(Mw)
$$

are the same for $i\in I_1$ and each $M\in N$.

The differences $c_i/\gamma_i-c_l/\gamma_l$ span $O^*$. Indeed if they all annihilate $a\in O$, choose $M\in L$ with $Mz=a$ and adjust it by $L_z$ to annul simultaneously all core reads. Applying the product to $z\otimes j$ gives $a=0$. Consequently $Nw=0$, which is impossible for nonzero $w\bmod D$ since $N$ has dimension five. Thus **every lift (1), (5) with $w\ne0$ is visible**. Moreover if $w=0$ and $\theta=0$, invisibility forces $B=0$ on $N$.

## 3. A simple point when the fixed space is generated by a core word

Assume $P(z)\cap U_y$ from [the fixed-space lemma](../core/exceptional-fixed.md) is a line generated by $u_0=u_*+u_{\rm pure}$, with $u_{\rm pure}$ supported on $I_0$. Assume also every noninjective multiplier for $X$ lies in $P(z)$. On the [point plane](../planes/point-plane.md), suppose for now that the saturated kernel at $D$ is exactly this line.

A first-order displacement $D_\epsilon=\langle k,z+\epsilon w\rangle$ of a section $u_0+\epsilon v$ of the kernel yields (1), (5) on $N$. Indeed for $M+\epsilon \dot M$ in the moving six-space one has $\dot Mz=-Mw,\ \dot Mk=0$. The degree-zero physical lift vanishes on $N$, so its derivative $B$ has columns in $D$, and

$$
V B(M)=D_Mv+D_{\dot M}u_0.
$$

On the core this gives (5) with $\theta(M)=\ell(\dot M)$. Physicality over the dual numbers follows from the bundle identity defining the kernel. To see the column condition at first order, use exchange on the free six-space over the dual numbers. Its reduction has no nonzero column map to $K/D$ satisfying the exchange relation by [the point-plane calculation](../planes/point-plane.md) §2, so neither does its first-order deformation.

For a corank-one matrix the tangent space of its determinant hypersurface consists exactly of directions in which a kernel generator lifts over the dual numbers. This follows by eliminating a unit minor of size three. If the quartic were singular at $D$, lifts would exist for two independent directions $w\in K/D$. By §2 every nontrivial combination of these two lifts would be visible, contrary to §1. Thus the quartic is smooth at this point. In particular, in this setting no repeated branch or ramification correction is needed.

For the unique local branch take a parameter $t$ at $D$, so $D(t)=\langle k,z+t w+\cdots\rangle$ with $w\ne0\bmod D$. Choose a frame of the moving $X$ whose first element has $\ell$ value one at the center and whose other five specialize to a basis of $N$. At the center the first output of the lift is $z\otimes j$. Dividing the other five outputs by $t$ gives independent limits modulo $z\otimes j$ by visible injectivity in §1. Consequently the six elementary divisor orders of the lift are exactly

$$
0,1,1,1,1,1 .                        \tag{6}
$$


## 4. A larger kernel in the core case

Keep the preceding assumptions except for the size of the saturated kernel at $D$. A literal kernel vector gives a pair (1) on $N$ by taking $B$ to be its physical lift restricted to $N$. If invisible, its lift on $X$ has rank at most one by §2, with $w=\theta=0$. Thus all invisible vectors of the saturated kernel are on the specified line. By §1 the saturated kernel has dimension at most two.

Suppose it has dimension two and let $u'$ be the second generator. Eliminate a unit minor of size two so the remaining matrix is a square block $G$ of size two vanishing at the point. Regard $u_0$ as the corresponding two-vector at the point. Then

$$
K/D\longrightarrow\mathbb C^2,\qquad
                    w\longmapsto (dG)(w)u_0
$$

is an isomorphism. Indeed a kernel direction $w\ne0$ would lift $u_0$ over the dual numbers. Its visible component could be canceled by subtracting a multiple of the visible vector $u'$ by §1. This would contradict §2, since the displacement $w$ in (5) is unchanged.

The incidence of kernel lines is now smooth of dimension one at $[u_0]$, as the derivative in the two plane directions is an isomorphism. Its fiber over the point is an entire projective line. Therefore this vertical component has multiplicity one and no horizontal branch passes through $[u_0]$. Each horizontal branch at $D$ has an injective physical lift there by assumption. This conclusion does not require the plane quartic to have multiplicity exactly two.

## 5. The cost on a four-row branch

Use the hypotheses and notation of [the four-row inequality](../planes/point-rows.md) §2 on the normalization. At a smooth exceptional point as in §3 let $I_j$ denote the support of all coordinates of $u(t)$ of order at most $j$, replacing the earlier support notation in this section. Put $r_j=\operatorname{rank} W_{I_j}$. The local cokernel length of $W\operatorname{diag}u(t)$ is

$$
\sum_{j\ge0}(16-r_j).
$$

Indeed, order the columns by vanishing order and choose an independent subset greedily. Each minimum weight basis has the same cumulative counts $r_j$. Its determinant has order equal to the displayed sum and the cokernel length is the minimum order of a maximal minor over the local discrete valuation ring.

By (6) there is a saturated six-space $S\subset D\otimes J$ at the point, obtained from the physical lift by dividing the five columns. Every second read outside $I_1$ kills $S$. Also $W_{I_1}$ spans a space containing $O\otimes R$, where $R$ is the total row space of $S$, by applying $WD_T$ to the physical lifts, including the divided ones, and using that $T\in L$ is unrestricted on $D$. If $\dim R=4$, $r_1=16$. If $\dim R=3$ and $r_1<16$, then $S=D\otimes R$ and the argument in [the pole count](../planes/point-count.md) §1 gives $r_1=15$. The same row direction $v$ accounts for every subsequent $j$ with $r_j<16$. Specifically its group $G_v$ is disjoint from each such $I_j$, so those contributions are bounded by the orders on the group exactly as for ordinary poles. This uses generality of $k$ also at the exceptional points, since the missing row directions come from finitely many subsets of the original labels. As $r_0\ge4$ by the original core, the additional cost beyond the ordinary pole count is at most twelve.

For the 38-label branch the bound can be reduced by two more. In the adjugate formula of the four-row inequality, the projected lift $h$ has rank at most one at the center, so its minors of order three vanish to order at least two, and every section constructed there has this common zero. Thus the bound $\deg\ker A\ge -4b$ improves by two at each such point.

The same estimates apply to any simple point where the physical lift vanishes identically at order zero but has an injective first coefficient. The elementary divisor orders are then $1^6$, $r_0\ge1$, and the adjugate sections vanish to order at least three. Thus on a 38-label branch the additional cost is at most $15-3=12$. On a 37-label branch the unadjusted cost is at most fifteen, to be compared with the coefficient sixteen of the word degree.

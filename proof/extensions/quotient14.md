# The two quotient operators at fourteen simultaneous dimensions

This note supplies the preliminary argument of [the fourteen-dimensional case](case18.md) up to its equations (1) and (2). It uses only the hypotheses in the first part of §1 there, including the absence of a column-preserving pair. We prove the independence of the two operator classes directly on the 38 active labels.

Let $O,K,J$ be four-spaces over $\mathbb C$. The first matrices $M:K\to O$ range over $L=\langle A,N\rangle^\perp$, with $A,N:K^*\to O^*$ as in [the selection theorem](../pencil/selection.md) in full column orientation. Write

$$
WD_M V(B)=MB,\quad D_M=\operatorname{diag} a_i(M),\qquad
    \Phi(u):M\longmapsto WD_M u,\quad M\in L .
$$

A physical word is $V(B)$ for some $B\in K\otimes J$. For general $y\in K^*$ use $Y=\ker y$, $P_y=\{xy^t\in L\}$,

$$
N_y=\bigcap_{M\in P_y}\ker WD_M,\qquad
 F=\{u:D_Mu\in V(Y\otimes J)\text{ for every }M\in P_y\}.
$$

The dimensions of $P_y,N_y,F$ are $2,14,6$. A general basis of $P_y$ identifies $F$ with the space of pairs of physical inputs on the two basis vectors. We have $F\subset Y\otimes E$, where $E\subset J\oplus J$ is the span of all paired rows, of dimension four. By [the pair bound](../pencil/pure.md) §§1–2 every nonzero pair has total column span at least two.


## 1. Two faithful multipliers

Let $b\in Y^*$ be general, $D=\ker b\subset Y$, $X=\{M\in L:MD=0\}$, $U_b=F\cap(D\otimes E)$. Thus $X$ has dimension six, with $M|_Y=s(M)b^t$ for an arbitrary $s(M)\in O$. Restriction of $L$ to $Y$ is surjective by independence of $Ay,Ny$. We call the elements of $U_b$ multipliers.

We have $\dim U_b=2$ generically. A contraction $F\to Y$ by any nonzero $\eta\in E^*$ has rank at least two. Otherwise a five-space would occur in $Y\otimes\ker\eta$, meeting the rank-one variety by projective dimension. Thus two different lines $[b]$ with a nonzero $b\otimes\eta\in F^\perp$ require different lines $[\eta]$. For any two-plane $T\subset Y^*$, $F\to T^*\otimes E$ is injective as its kernel would have column rank at most one. So

$$
\dim (F^\perp\cap(T\otimes E^*))=8-6=2 .
$$

At most two distinct $[b]\in\mathbb P T$ give such rank-one elements. Indeed any two with different first directions have both factors independent, so no other member of their projective line has rank one. Hence contraction by general $b$ maps $F$ onto $E$, proving the claim.

Every nonzero $u\in U_b$ gives an injection $X\to\mathbb C^{38}$, $M\mapsto D_M u$. For any set $I$ of active labels write $K_I$ for the total column span of all physical inputs whose words are supported on $I$. If $I=\operatorname{supp}u$ then $D\subset K_I$ by the radial evaluations. A general $D$ is contained in none of the fixed proper spaces on this finite list, so $K_I=K$. Exact multiplication shows that $D_Mu=0$ implies $MK_I=0$, proving the injection. We call this property faithfulness.


## 2. Exchange at a single normal

Write $R=N_y/V(Y\otimes J)$, of dimension two, and choose a linear lift $k:R\to N_y$. For $M|_Y=s b^t$ put

$$
G_b(s,h)=WD_M k(h).
$$

This is trilinear, since $\Phi(k(h))$ vanishes on $P_y$. Changing the lift changes $G_b(-,h)$ by a physical row map $s\mapsto s\otimes v$, $v\in J$. Write brackets for the class modulo these maps.

For $u\in U_b,\ M\in X$, commuting $D_M$ with both radial diagonals gives $D_Mu\in N_y$. Write

$$
D_Mu=V H_u(M)+ k(\alpha_u(s)),\qquad H_u(M)\in Y\otimes J .
$$

The extra coefficient $\alpha_u$ and $t_u(s)=b^t H_u(M)$ depend only on $s$, since both vanish on $P_y$. Exchanging $M,M'$ gives

$$
s'\otimes t_u(s)+G_b(s',\alpha_u(s))
              =s\otimes t_u(s')+G_b(s,\alpha_u(s')).            \tag{1}
$$


There is a single linear map $\tau:R\to J$ such that $t_u=\tau\alpha_u$ for both multipliers and all their combinations. First, $t_u=0$ on $\ker\alpha_u$ by (1) on two independent vectors there. If some $\alpha_u$ is onto, so is the general one, and its factor $\tau_u$ is unique and rational in $u$ on a pivot chart. For $h=\alpha_u(s)$ and $s'\in\ker\alpha_u$, (1) gives $G_b(s',h)=-s'\otimes\tau_u(h)$. Thus for every fixed $h$ and every column index $j$, $-\tau_u(h)_j$ is an eigenvalue of the fixed matrix $s'\mapsto G_b(s',h)_j$. It is constant in $u$ by irreducibility. Hence one $\tau$ works by linearity.


If every $\alpha_u$ has rank at most one, their space has a common source functional or common image line by the minors of sums. With a common source functional $l$ write $\alpha_u=h_u l,\ t_u=j_u l$, with $j_u=0$ if $h_u=0$. This gives the required linear factorization. With a common image line $\langle h\rangle$ write $\alpha_u=h l_u$. For $l_u\ne0$, $t_u=j_u l_u$ and $G_b(-,h)+(-)\otimes j_u$ has rank at most one by (1). The row $j_u$ must be the same for all such $u$ because a nonzero physical row map has rank four. This finishes the factorization, including the zero case.

At this one normal add $V(B_h)$ to $k(h)$ with $b^tB_h=\tau(h)$ and columns in $Y$, linearly in $h$. With the adjusted lift all the $H_u(M)$ lie in $D\otimes J$. Thus the images of all multipliers lie in a ten-space.

### Quadrics on a common support

Let $I$ be the joint support of $U_b$, constant on a dense open set of flags. Put

$$
\mathcal Z=\{Q\in\operatorname{Sym}^2 X:
                  Q(a_i|_X,a_i|_X)=0\ \ (i\in I)\}.
$$

For a basis $u,w$ of multipliers the faithful six-spaces of their evaluations intersect in dimension $a\ge2$. Take injections $P,T:\mathbb C^a\to X$ giving these common vectors $D_{Pr}u=D_{Tr}w$. Every nonzero pencil combination of $P,T$ is injective by faithfulness of all combinations of $u,w$.

For an alternating $a\times a$ matrix $J_0$,

$$
PJ_0T^t-TJ_0P^t\in\mathcal Z .
$$

Indeed each $a_i|_X$, $i\in I$, gives proportional rows on $P,T$, allowing a zero row. For nonzero $J_0$ we cannot have $PJ_0T^t=TJ_0P^t$. Its image would then equal both $P(\operatorname{im}J_0)$ and $T(\operatorname{im}J_0)$. The two restricted maps would form a square pencil with no nonzero singular member over $\mathbb C$. Hence $\dim\mathcal Z\ge\binom a2\ge1$. The same argument applies to a larger family of faithful words by choosing $u$ with the full joint support of that family.

In particular $u\mapsto\alpha_u$ is injective at the general flag. Otherwise at general $D$ there exists a nonzero word satisfying $D_Mu=V H(M)$ with $H(M)\in D\otimes J$ for all $M\in X$. This condition is intrinsic to $D$, and any such word belongs to $U_b$ by radial evaluation. Take a local section over a Grassmann chart by solving the linear equations on an open set of constant rank. Its support stays inside $I$, shrinking the open set if needed. Differentiate $WD_M^2 u=0$ along a tangent $A_1:D\to K/D$, extending $M$ in its moving six-space. With $\bar M:K/D\to O$ the induced map, $\dot M|_D=-\bar M A_1$, so

$$
\tfrac12 WD_M^2\dot u=\bar M A_1 H(M).
$$

Pairing with $Q\in\mathcal Z$ kills the left side. The right side provides every product of an entry of $\bar M$ and an entry of $H(M)$, varying $A_1$ and the output coordinate. Both lists span $X^*$ by faithfulness. This would force $\mathcal Z=0$.


## 3. A fixed kernel of the operator classes

Revert to a lift fixed over the entire normal plane. Suppose some $0\ne h\in R$ gives zero class $[G_b(-,h)]$ at every $b$. By linearity in $b$ we may change the lift of $h$ once so that $\Phi(k(h))=0$. If all classes vanish, make this choice for a whole basis. We treat this alternative at general $Y$.

First suppose the other class is generically nonzero. At a general normal, there is a nonzero $u$ with $\alpha_u$ valued in $\langle h\rangle$. Indeed in a basis starting with $h$, let $l_u$ denote the second component. If nonzero, (1) forces $t_u=j_u l_u$ and the other operator after a physical row correction has rank one with row $l_u$, by applying the equation first on $\ker l_u$. The correction is unique by rank four of a nonzero physical row map, hence the projective $l_u$ is fixed. The map $u\mapsto l_u$ from a two-space therefore has kernel. For a word in this kernel (1) gives $t_u=0$. If all classes vanish, every $u$ has $t_u=0$.

Choose a local section of the indicated kernel at general $b$, or an arbitrary multiplier section if both classes vanish. We have

$$
WD_M^2u=0,\qquad D_Mu=V H_u(M)+k(\alpha_u(s)),
      \qquad H_u(M)\in D\otimes J,\quad\Phi(k(\alpha_u(s)))=0.
$$

Differentiate in $b$ with $s$ fixed, lifting $\dot M|_Y=s\dot b^t$. Pairing with $Q\in\mathcal Z$ leaves

$$
Q(s,\dot b^tH_u)=0
$$

componentwise, since $\dot u$ is supported in $I$. Therefore $Q(P_y^\perp)\subset\ker H_u$, with $P_y^\perp\subset X^*$.


In the one-class case $\dim\ker H_u\le1$ by faithfulness. In the zero-class case $Q(P_y^\perp)$ is in the common kernel for both multipliers. Its dimension is again at most one since on this common kernel every nonzero multiplier injects into $k(R)$, of dimension two, and a two-dimensional domain would give an everywhere-invertible complex pencil.

Fix general $D$ and vary $y$ through general points of $\mathbb P(D^\perp)$. The support $I$ and $\mathcal Z$ are unchanged. By symmetry $\dim(\operatorname{im}Q\cap P_y)\ge\operatorname{rank}Q-1$ and different $P_y$'s are disjoint. Thus $\operatorname{rank}Q\le2$. Rank two would put infinitely many projective rank-one matrices on the line $\mathbb P(\operatorname{im}Q)$, so the entire line consists of rank-one matrices. Their right factors vary, so they have a common left factor, which would annihilate $Ay,Ny,Az,Nz$ for distinct $[y],[z]\in\mathbb P(D^\perp)$. These form a basis by the [complementarity argument](case18.md) §1. Rank one is impossible since $a_i|_X$, $i\in I$, separate $X$. This contradicts $\mathcal Z\ne0$.

In particular $\Phi$ is injective. Any nonzero kernel word belongs to every $N_y$ and is nonphysical by unrestricted evaluation of $M\in L$ on any nonzero column. Its class in $R$ would therefore supply the fixed kernel just excluded.


## 4. A moving kernel gives a fixed three-space

Suppose that $h\mapsto[G_b(-,h)]$ has rank at most one at general $b$, hence at all $b$. With a fixed kernel excluded, these maps have a common image line by the rank-one space calculation. Thus for one nonphysical $T_Y:O\to O\otimes J$ we have

$$
[G_b(-,h)]= b(v_h)[T_Y]
$$

where $h\mapsto v_h$ embeds $R$ into $Y$. Denote its image by $D_Y$. Adjusting the lifts by physical words with columns in $Y$, linearly in $h$, gives $G_b(s,h)=b(v_h)T_Y(s)$ for all $b$. In particular the operators $M\mapsto T_Y(Mv)$, $v\in D_Y$, belong to $\operatorname{im}\Phi$.

For general $Y$ the space of tensors

$$
\sum_j v_j\otimes[T_j]\in
       Y\otimes\big(\operatorname{Hom}(O,O\otimes J)/\{\text{physical row maps}\}\big)
       \quad\text{with}\quad
      \big(M\mapsto\textstyle\sum_jT_j(Mv_j)\big)\in\operatorname{im}\Phi
$$

equals $D_Y\otimes[T_Y]$. Indeed these tensors give elements of $R$ since the operators vanish on $P_y$, and the coefficients are unique by injectivity of $\Phi$. This map into $R$ is injective since $M|_Y$ is unrestricted. The two dimensions already exhibited fill it.


For two general hyperplanes $Y,Y'$, take $0\ne v\in D_Y\cap Y'$. Then $v\otimes[T_Y]$ belongs to the space for $Y'$, so $[T_Y]$ and $[T_{Y'}]$ span the same line. Fix one representative $T$ of it. The columns $v\in K$ for which $M\mapsto T(Mv)$ belongs to $\operatorname{im}\Phi$ form a fixed subspace $D_0$ meeting general $Y$ precisely in $D_Y$. Thus $\dim D_0=3$. We obtain a fixed linear lift $k_0:D_0\to\mathbb C^{38}$ satisfying

$$
WD_M k_0(v)=T(Mv),\qquad
        N_y=V(Y\otimes J)\oplus k_0(Y\cap D_0).                  \tag{2}
$$

Choose $T$ of rank one if its class permits this, replacing $k_0$ by the corresponding physical adjustment.

Let $v$ span $D\cap D_0$, and complete by $v'\in Y\cap D_0$ with $b(v')=1$. Write $l_u(s)$ for the coefficient on $k_0(v')$ in $D_Mu$, for $u\in U_b$. Equation (1) becomes

$$
s'\otimes t_u(s)+l_u(s)T(s')
                 =s\otimes t_u(s')+l_u(s')T(s).
$$

If $l_u\ne0$, it forces $t_u=j_u l_u$ and $T(-)+(-)\otimes j_u$ of rank one, with row proportional to $l_u$. By choice of $T$, and the rank-four test, $T$ has rank one and $j_u=0$. When $l_u=0$, again $t_u=0$.


## 5. A common family of words on $D$

Define the space

$$
A_D=\{u:D_Mu\in V(D\otimes J)+\langle k_0(v)\rangle
                     \text{ for every }M\in X\}.
$$

This sum is direct by (2). Write the unique expression for $u\in A_D$ as

$$
D_Mu=V H_u(M)+\beta_u(M) k_0(v),\qquad H_u(M)\in D\otimes J.   \tag{3}
$$

Then $u\mapsto\beta_u\in X^*$ is injective by the exclusion of purely physical multipliers in §2. For each general $Y$ containing $D$, $A_D$ contains the kernel of $u\mapsto l_u$ on $U_b$, of dimension at least one and at least two if $T$ has rank greater than one. These words have $\beta_u(P_y)=0$. The union of the radial planes $P_y$ for general $[y]\in\mathbb P(D^\perp)$ spans $X$. Indeed three such planes are in direct sum since a relation would give a nonzero left factor annihilating $Ay,Ny,Az,Nz$ for a basis $y,z$ of $D^\perp$. Thus $A_D$ has dimension strictly greater than these lower bounds. We have

$$
\dim A_D\ge2,\qquad \dim A_D\ge3\text{ if }\operatorname{rank}T>1 .
$$


Every nonzero $u\in A_D$ is faithful. Suppose $D_{M_0}u=0$ for $0\ne M_0\in X$. With $I_u=\operatorname{supp}u$ this implies $D+K_{I_u}\ne K$ as $M_0$ kills the sum. A general $D$ is transverse to each space on the finite list, so $D\cap K_{I_u}=0$. Hence $H_u$ is zero on $\ker\beta_u$ by (3).


It follows that all first reads on $I_u$ are proportional on $X$, hence on $L$. To see the last step, any two independent reads on $L$ span with the anchors a projective three-space of original coefficients. Its rank-one locus has dimension at most one, as a surface would meet the anchor line. The planes $D^\perp$ killed by a rank-one member therefore have at most three parameters. The same holds for rank-two members, each having just its kernel as a possible plane. Thus no such dependence occurs on general $X$. Individual reads are nonzero by general radial evaluation.

For $M_1\in X$ with $\beta_u(M_1)=1$ write $B=H_u(M_1)$. Since $D_{M_1}u$ is supported on $I_u$, its operator

$$
M\mapsto M B+T(Mv)\quad (M\in L)
$$

has rank at most one. If any column $d$ of $B$ is independent of $v$, then on $Mv=0$ the values $Md$ span at least two dimensions by codimension two of $L$, impossible. Hence $B=v\otimes j_0$. By freedom of $Mv$, the map $T(-)+(-)\otimes j_0$ has rank at most one. By choice of $T$ this forces $T(s)=\ell(s)C$ of rank one and $j_0=0$. But $\ell(Mv)$ would then be proportional on $L$ to a first read. The map $v\mapsto \ell(-v)|_L$ is injective by absence of a rank-one pencil member. As $[v]$ is general in $\mathbb P D_0$, all finitely many such proportionalities are avoided. This proves faithfulness.


## 6. Three quadrics suffice

Take two independent members of $A_D$ with joint support the whole support $I_0$ of $A_D$. Their evaluations lie in the same nine-space by (3), so the intersection has dimension at least three. Let $P,T_1:\mathbb C^3\to X$ lift three independent common vectors. By §2 we have a three-space

$$
\mathcal Z_0=\{P J_0 T_1^t-T_1 J_0 P^t:J_0^t=-J_0\}
$$

of quadrics vanishing on all first reads on $I_0$. This space contains a rank-four member. Indeed the images of $P,T_1$ cannot coincide since the pencil is everywhere injective. The solutions of $Pr=T_1r'$ therefore have dimension at most two. Each nonzero solution gives independent $r,r'$ and specifies just one two-plane $\langle r,r'\rangle$. Their projective parameter space has dimension at most one. Hence a general two-plane $B_2\subset\mathbb C^3$ has $PB_2\cap T_1B_2=0$, and taking $J_0$ with image $B_2$ gives rank four.

Write $H_u(M)=v\otimes h_1(M)+v_2\otimes h_2(M)$ with $v,v_2$ a basis of $D$. Use any $u\in A_D$ at general $D$, extending it over a neighborhood by the constant-rank equations for $A_D$, with support inside $I_0$. Again $WD_M^2u=0$ there by (2)–(3). Differentiating in the tangent $A_1:D\to K/D$ gives

$$
\tfrac12 WD_M^2\dot u
           =\bar M A_1 H_u(M)+\beta_u(M)T(\bar M A_1v).
$$


Pair with any $Q\in\mathcal Z_0$ and vary $A_1v,A_1v_2$ independently. Identifying elements of $X$ with maps $K/D\to O$, we obtain

$$
Q h_{2j}=0,\qquad Q h_{1j}=-T_j\circ(Q\beta_u),      \tag{4}
$$

where $j$ indexes output columns and $T_j:O\to O$. For $u\ne0$, the $h_{ij}$ together with $\beta_u$ span $X^*$ by faithfulness. Hence $Q\beta_u\ne0$ whenever both $Q,u$ are nonzero.

If $T$ has rank greater than one, put $S_0=\sum_{Q\in\mathcal Z_0}\operatorname{im}Q$. The bilinear map $(Q,u)\mapsto Q\beta_u$ takes values in $S_0$, so

$$
\dim S_0\ge \dim\mathcal Z_0+\dim A_D-1\ge5.
$$

Indeed its linear kernel avoids the projective Segre variety. On $S_0$ every second row $h_2$ vanishes by (4). Thus for every nonzero $u\in A_D$ the map $M\mapsto D_Mu$ injects $S_0$ into the same five-space $V(v\otimes J)+\langle k_0(v)\rangle$. This is impossible even in dimension five by the determinant of two such maps.

If $T(s)=\ell(s)C$, take $Q$ of rank four and any $u\ne0$ in $A_D$. Put $\lambda=\ell\circ(Q\beta_u)\in(K/D)^*$. By (4), $\operatorname{im}Q$ lies in the span of $Q\beta_u$ and the $C_j\otimes\lambda$, each of which belongs to $X$. For nonzero $\lambda$, the matrices of right factor $\lambda$ in $X$ have dimension two by complementarity. Thus in all cases $\operatorname{rank}Q\le3$, a contradiction.

Together §§3–6 prove that $h\mapsto[G_b(-,h)]$ is injective at general $b$.


## 7. Correcting the two independent classes simultaneously

At each general $b$ make the single-normal correction of §2. Call the corrected operators $G_b^0$. In a basis of $R$, let $\mathcal P\subset O^*\oplus O^*$ consist of the rows $(p,q)$ obtained by applying scalar tests to these two operators. The two-space of $\alpha_u=(l,m)$ from §2 satisfies

$$
p\wedge l+q\wedge m=0                     \tag{5}
$$

for every such row by (1).

If some $p,q$ are independent, expand in a basis beginning with these covectors. Then

$$
(l,m)=(ap+b_1q,b_1p+dq).
$$

This two-space of symmetric matrices contains an invertible member since the determinant conic has no line. Substituting its independent pair into (5) puts every row $(p',q')$ in $\langle p,q\rangle\oplus\langle p,q\rangle$. For $p'=A p+Bq,\ q'=C p+E_1 q$, the linear form

$$
-Ba+(A-E_1)b_1+Cd
$$

vanishes on the two-space. Its coefficient triple lies in a fixed line and the map to these coefficients has kernel dimension one. Thus $\dim\mathcal P\le2$. If no row has independent entries the rows have either a common covector direction or a common dependence on the two coordinates by the minors of sums. A common dependence is forbidden by independence of the operator classes. So the same dimension bound holds.

Consequently $G_b^0:O\otimes R\to O\otimes J$ has rank at most two and its rows as covectors on $O$ jointly span at most two dimensions.


For fixed general $Y$ solve the equations $t_u=\tau_b\alpha_u$ over the rational function field in $b$, using a rational basis of $U_b$. Such a solution exists by linear algebra and §2. The rank bounds apply to this correction since (5) suffices. For every basis vector $h$ and every column $j$, the rational function $-\tau_b(h)_j$ is an eigenvalue of $s\mapsto G_b(s,h)_j$, since the corrected map has a nontrivial kernel. A rational root of the monic characteristic polynomial belongs to the polynomial ring by clearing denominators. Its degree is at most one by comparison with the homogeneous characteristic coefficients, and it vanishes at zero. Thus $\tau_b$ is linear in $b$. One physical correction to the initial lift realizes this for every normal. The rank bounds extend to all $b$ by the minors, with the multiplier identities holding on the general open set. This proves the setup required in [the fourteen-dimensional proof](case18.md).

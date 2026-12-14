# Two moving multiplier directions at simultaneous dimension fourteen

**Theorem.** Consider an exact complex formula of length 40 for multiplication of four-by-four matrices. Take an eligible pencil of first reads with full combined column support in the sense of [the pencil selection theorem](../pencil/selection.md). Suppose 38 positions are active on its annihilator. At a general radial flag, in the notation of [the paired-input and simultaneous-kernel bounds](../pencil/radial.md), the tuple

$$
(f,r,e,g,n)=(6,3,4,4,14)
$$

is impossible.

This proof concerns exact rank over $\mathbb C$. It takes the pencil, orientation and active length as hypotheses. It does not interchange an orientation of full column support with one having smaller column support. The argument uses $f,r,e,n$ directly.

## 1. The setup and the prior reductions

Let $K,O,J$ be four-spaces. A first input is a map $M:K\to O$, a second input is $B\in K\otimes J$, and the product lies in $O\otimes J$. Write $A,N:K^*\to O^*$ for a basis of the first pencil and $L=\langle A,N\rangle^\perp$. Every nonzero pencil member has rank at least two, the normal rank is at least three, and $\operatorname{im}A+\operatorname{im}N=O^*$. On the 38 active labels the formula reads

$$
W D_M V(B)=MB \qquad(M\in L).
$$

Here $V$ evaluates the second reads, $W$ synthesizes the output, and $D_M$ has diagonal entries $a_i(M)$, the first reads. The map $V$ is injective. Indeed $M v$ fills $O$ for any nonzero $v\in K$, since failure would give a rank-one member of the pencil.

For general $y,z\in K^*$ the four covectors $Ay,Ny,Az,Nz$ are independent. First, $Ay,Ny$ are generically independent since pointwise dependent maps, one of rank at least two, are proportional. If their two-planes met pairwise, they would all lie in a three-space or contain a common line. To see this, fix two different planes. Any plane meeting both lies in their sum or contains their intersection. Both conditions are closed, and the family is irreducible. The three-space option violates full combined image. Modulo a common line the maps would be pointwise dependent, with some combination still of rank at least two. Proportionality would give an original pencil member of rank at most one. This proves independence. In particular for a general plane $D\subset K$ the same independence holds for **every** basis $y,z$ of $D^\perp$.

Take a general $Y=\ker y$, and set

$$
P_y=\{xy^t\in L:x\in O\},\qquad
 N_y=\bigcap_{M\in P_y}\ker(WD_M).
$$

We have $\dim P_y=2,\ \dim N_y=n=14$. Choose a general basis $M_1,M_2$ of $P_y$. The two radial diagonals are invertible on the active labels by the [general incidence construction](../pencil/selection.md). Let

$$
F=\{u\in\mathbb C^{38}:D_{M_j}u=V(B_j(u)),\
                        B_j(u)\in Y\otimes J,\ j=1,2\}.
$$

We identify $F$ with its space of paired inputs $(B_1(u),B_2(u))$. Its dimension is $f=6$. The combined paired rows span $E\subset J\oplus J$ of dimension $e=4$, so $F\subset Y\otimes E$. Evaluation of $E$ at a general radial direction has rank $r=3$. By [the pure-pair obstruction at $n\le14$](../pencil/pure.md) every nonzero member of $F$ has joint column rank at least two.

For a general nonzero $b\in Y^*$, set

$$
\begin{split}
  D&=\ker(b:Y\to\mathbb C),\qquad U_b=F\cap(D\otimes E),\\
  X&=\{M\in L:MD=0\},\qquad M|_Y=s(M)b^t\quad(M\in X).
 \end{split}
$$

The map $L\to\operatorname{Hom}(Y,O)$ is surjective with kernel $P_y$, by dimension. Thus $\dim X=6$, $s:X\to O$ is onto and $\ker s=P_y$. By [the plane-multiplier count](quotient14.md), $\dim U_b=2$ generically. In particular distinct projective normals give disjoint multiplier spaces, since their joint columns would otherwise lie on a line.

The [quotient-operator calculation](quotient14.md) §§2–7 applies with these hypotheses. It proves injectivity of $v\mapsto[M\mapsto W D_M v]$ on the active coordinates and independence of the two operator classes modulo physical row maps at the general normal. For $R=N_y/V(Y\otimes J)$, of dimension two, it gives one linear lift $k:R\to N_y$, fixed as $b$ varies, such that for $u\in U_b,\ M\in X$,

$$
\begin{split}
        D_Mu&=V H_u(M)+k(\alpha_u(s(M))),\qquad H_u(M)\in D\otimes J,\\
        W D_M k(h)&=G_b(s(M),h),\\
        W D_M^2u&=G_b(s(M),\alpha_u(s(M))).                        \tag{1}
 \end{split}
$$

The map $u\mapsto\alpha_u\in\operatorname{Hom}(O,R)$ is injective at the general flag. For general $b$, both the rank of $G_b:O\otimes R\to O\otimes J$ and the dimension of the combined covector space $E_b\subset O^*$ of all $G_b(-,h)$ are at most two. For every output test yielding a row $(p,q)\in O^*\oplus O^*$ and $\alpha_u=(l,m)$ in the same basis of $R$, exchange gives

$$
p\wedge l+q\wedge m=0.                 \tag{2}
$$

In particular $G_b(-,h)\ne0$ for nonzero $h$ at a general normal. The correction is obtained by solving linear equations for the physical row over the field of rational functions in $b$. Integrality of the resulting eigenvalues gives linear dependence on $b$, as in the cited calculation. On varying $y$ one may use a rational pivot chart and then a local algebraic choice of any simple root used below.

## 2. Faithfulness, eigenwords and a common kernel

For each label set $I$, take the total column space $K_I\subset K$ of all matrices $B$ with $V(B)$ supported in $I$. These finitely many spaces are fixed before choosing $Y$. If $0\ne u\in U_b$ then $D\subset K_{\operatorname{supp}u}$ by the two radial evaluations and absence of pure pairs. At fixed general $Y$, a proper one of the $K_I$ can contain $D$ at only finitely many $[b]$ in total. At every other point, $D_Mu=0$ implies $M=0$ on $L$, since decoding on the supported physical inputs makes $M$ kill all of $K$. We call this property faithfulness. In particular it holds at the general point of every curve in the plane of normals, even for a limiting multiplier plane.

For every nonzero radial direction $M_0\in P_y$, $u\mapsto D_{M_0}u$ is injective on $F$. Indeed a nonzero kernel would supply a nonzero physical eigenword of the ratio $D_{M_1}^{-1}D_{M_2}$. For each possible support of a physical eigenword choose in advance a nonzero physical input $B_*$ with that support. If an eigenword with that support exists for a general flag, $V(B_*)$ has the same eigenvalue $\mu$, since the operator is diagonal. Decoding yields $(M_2-\mu M_1)B_*=0$, hence $y^t B_*=0$, avoided by general $y$.

We will also use

$$
\bigcap_{u\in U_b}\ker H_u=0               \tag{3}
$$

at a general $b$. Here is the argument of [the rank-one normal proof](../core/normal14.md), §1. A nonzero common kernel would give a rational choice $M(b)\in X$ taking $D_{M(b)}U_b$ into the fixed two-space $k(R)$. Clear denominators and remove common factors to get a polynomial vector of degree $q\ge0$. Likewise take primitive polynomial Plücker coordinates of $U_b$ of degree $d>0$, since this plane moves. At a general point of every curve both representatives are nonzero. The limiting plane stays in $F$ with columns in $D$ by closedness. Applying $\bigwedge^2 D_{M(b)}$ to its Plücker vector gives a vector on the fixed line $\bigwedge^2 k(R)$, nonzero generically along every curve by faithfulness. This is impossible for a homogeneous scalar polynomial of degree $2q+d>0$ times a fixed vector.

## 3. A unique square relation of rank three or four

Let $I$ be the union of supports of $U_b$, constant on a dense open set of flags. Set

$$
\mathcal Z_D=\{Q\in\operatorname{Sym}^2 X:
                Q(a_i|_X,a_i|_X)=0\text{ for every }i\in I\}.
$$

This space depends only on $D$, not on the hyperplane through it, on the chosen open set.

For a basis $u,v$ of $U_b$, the two images $D_Xu,D_Xv$ are six-dimensional by faithfulness, inside $V(D\otimes J)+k(R)$ of dimension ten by (1). If their intersection has dimension $a\ge2$, take injections $P,T:\mathbb C^a\to X$ giving all common vectors

$$
D_{Pw}u=D_{Tw}v.
$$

Every nonzero pencil combination of $P,T$ is injective, since dependence of $Pw,Tw$ for any nonzero $w$ violates faithfulness of some combination of $u,v$. For every skew matrix $J_0$, $P J_0 T^t-T J_0 P^t$ belongs to $\mathcal Z_D$. Indeed the two rows induced on $P,T$ by each supported first read are dependent. The map from skew matrices is injective. If $P J_0 T^t=T J_0 P^t$, its image would equal both $P(\operatorname{im}J_0)$ and $T(\operatorname{im}J_0)$. A nonzero common image would yield two isomorphisms on $\operatorname{im}J_0$ with the same target, some nontrivial combination of which is singular over $\mathbb C$. Thus $\dim\mathcal Z_D\ge\binom a2\ge1$.

There exists a nonzero multiplier $u$ with

$$
\alpha_u(s)=l(s)h,\qquad G_b(s,h)=l(s)C       \tag{4}
$$

for nonzero $l,h,C$. If some row $(p,q)$ in (2) has independent entries, the solutions have the form

$$
\alpha_u=\begin{pmatrix}x&v\\v&z\end{pmatrix}
                                      \binom{p}{q}.
$$

The two-dimensional pencil of symmetric matrices has a nonzero rank-one member. If every row is a dependent pair, they have a common $O^*$ factor or a common $R^*$ factor by the rank-one space argument. A common $R^*$ factor is impossible by independence of the classes. With a common $O^*$ factor, (2) and independence of the classes force both entries of every $\alpha_u$ onto that line. In either case a rank-one $\alpha_u$ exists, and (2) yields the second part of (4). A choice can be continued on a local algebraic branch at a general point, taking a reduced root in case of multiplicity. We use characteristic zero here.

Take any nonzero $Q\in\mathcal Z_D$ and abbreviate $s^*l$ by $l$ in its arguments. By (1) and (4),

$$
W D_M^2u=l(s)^2 C,\qquad Q(l,l)=0.
$$

Fix $Y$ and differentiate in direction $\dot b$ while keeping $s$ fixed, using a linear extension $\dot M|_Y=s\dot b^t$. Pair with $Q$ on the initial $X$, coordinate by coordinate. The term with $\dot u$ disappears by fixed support. Half the cross term on the left is

$$
W D_{\dot M}D_Mu=s\,\dot b^t H_u(M)+l(s)G_{\dot b}(s,h).
$$

Differentiate $G_b(s,h)=l(s)C$ as well, and cancel the terms with $\dot l$. This gives

$$
Q(s,\dot b^t H_u)=Q(l,G_b(s,\dot h)).      \tag{5}
$$

Here the notation on the left uses the first variable for each coordinate of $s$ and the second for each coordinate of $\dot b^t H_u$.

The right side cannot vanish for every $\dot b$. Otherwise $S_0=Q(P_y^\perp)\subset\ker H_u$. On this kernel $l$ is injective by (1), (4) and faithfulness. Thus $Ql\in S_0$ and $Q(l,l)=0$ give $Ql=0$, and symmetry now gives $l(S_0)=0$, so $S_0=0$. This puts $Q$ in $\operatorname{Sym}^2 P_y$. But a nonzero binary quadratic vanishing on the supported radial reads allows at most two projective directions there. Then $D_{M_1}^{-1}D_{M_2}$ has at most two eigenvalues on $I$. For any nonzero multiplier its two physical radial evaluations are a vector and its image by this diagonal ratio. Spectral interpolation of degree at most one gives a nonzero physical eigenword, impossible by §2.

It follows that the projective direction of $h$ in (4) must move with $b$. Also $E_b$ must have dimension two. For any complementary covector $l'$ to $l$ in $E_b$, $Q(l,l')\ne0$, or the right side of (5) would vanish in every direction. Thus $Q$ is nonsingular on $s^* E_b$, and the linear map $Q\mapsto Q(l,l')$ on $\mathcal Z_D$ is injective. This proves uniqueness of the projective square relation.

We conclude $a=2$ and $D_X U_b=V(D\otimes J)+k(R)$, where the left side denotes linear span. Thus $I$ consists of all 38 labels, since all second reads are nonzero on general $D\otimes J$. Let $S=\operatorname{im}Q$. From the determinant construction,

$$
S=\operatorname{im}P+\operatorname{im}T,
                    \qquad r_*:=\dim S\in\{3,4\}.                 \tag{6}
$$

Indeed if the image planes are disjoint, $Q$ is a four-variable determinant of rank four. If they meet on a line, a simultaneous change of basis gives $Pe_1=Te_2$ since the two preimages are independent, and the determinant is a ternary square minus a product. Coincident images are impossible by injectivity of all pencil combinations.

## 4. Two different roots and the possible image families

There is a row with independent entries $p,q$ in (2), since $E_b$ has dimension two and a common $R^*$ factor is impossible. In the basis of §3, the symmetric plane of the $\alpha_u$ is exactly the kernel of the nonzero functional defined by $Q|_{s^*E_b}$. This follows by testing the last identity in (1) against the output test giving $(p,q)$. Since the binary quadratic is nonsingular, this plane is spanned by two distinct rank-one matrices. Hence, for a basis $u_1,u_2$ of multipliers,

$$
\alpha_{u_j}(s)=l_j(s)h_j,\qquad
 G_b(s,h_j)=l_j(s)C_j,\qquad Q(l_j,l_j)=0,\quad Q(l_1,l_2)\ne0.     \tag{7}
$$

The $l_j$ are independent and so are the $h_j$. The $C_j$ are independent if $G_b$ has rank two.

For generic rank one, (1), (3), (5), (6) and (7) are exactly the inputs to [the common output proof](../core/one14.md) and [the rank-one normal proof](../core/normal14.md), §§2–4. They exclude respectively a fixed output line and a moving output line with a common source functional. These exhaust a linear space of maps of rank at most one. The radial-line argument used there is recorded separately in §5 below and does not require rank two.

Henceforth $G_b$ has generic rank two. Its row plane is the image of $G_b^*$ in $O^*\otimes R^*$. Contracting these rows with $R$ gives the covectors spanning $E_b\subset O^*$. The row plane cannot be fixed. Indeed the projective $h$ for which $G_b(-,h)$ has rank one are precisely the two roots in (7), as a combination with two nonzero coefficients has rank two. This test depends only on the row plane, and neither root can be fixed by (5).

Two general image planes must meet. Otherwise the rank of the sum of their maps is the dimension of the sum of their row planes, and is at most two, forcing the row planes to agree generically. Thus varying image planes have a common line or lie in a three-space by the argument of §1. The case without a common line is excluded in [the alternating-family proof](../core/alternating14.md), using (3), (5)–(7) and the transverse tangent below. The case with a common line is excluded by [the root-line degree argument](common14.md), using (1), (5) and (7). We finish the proof for a fixed image plane in §§6–8.

## 5. The two special derivatives and the radial-line obstruction

Write $H_j=H_{u_j}$ and let $i:X\hookrightarrow O\otimes D^\perp$ be the inclusion. By (5) and (7), for some $0\ne z_j\in D$ one has

$$
H_j Q s^*\phi=z_j\otimes C_{3-j}^t\phi
                        \qquad(\phi\in O^*).                       \tag{8}
$$

The direction $z_j$ represents the derivative of the projective root $h_j$ in $b$. In (5) the component of $\dot h_j$ on $h_j$ disappears, and the component on $h_{3-j}$ pairs with $Q(l_j,l_{3-j})\ne0$. Its dependence on $\dot b$ kills the radial rescaling of $b$.

For a tangent $B:D\to K/D$ vary the flag, extending $M$ with $\dot M|_D=-i(M)B$. This can be done for every tangent since $\dim X$ is locally constant. Differentiate $W D_M^2 u_j=l_j(s)^2 C_j$ and pair with $Q$. The $\dot u_j$ term disappears by fixed support, the $\dot C_j$ term by $Q(l_j,l_j)=0$. Half the cross term is

$$
-i(M)B H_j(M)+l_j(s)W D_{\dot M} k(h_j).
$$

The last term lies in $\mathcal C_j=\langle G_t(s',h_j):t\in Y^*,\,s'\in O\rangle$, since $\dot M\in L$ and its restriction to $Y$ is a sum of rank-one maps. Thus, after reordering factors,

$$
(i\otimes H_j)Q\in \mathcal C_j\otimes D^\perp\otimes D,
          \qquad
          ((i\otimes H_j)Q)|_Y=C_{3-j}\otimes b\otimes z_j .       \tag{9}
$$

The second part is (8). All derivative calculations are local at general flags, where the roots are simple.

Use $u_1,u_2$ for the overlap $D_{Pa}u_1=D_{Ta}u_2$ of §3. Independence of $h_1,h_2$ makes all the common vectors physical, giving $H_1(Pa)=H_2(Ta)\ne0$ for $a\ne0$. The restrictions of $l_1,l_2$ to $S$ via $s$ are independent by (7). Hence

$$
\dim(D_S u_1+D_Su_2)=2r_*-2,\qquad
 \dim\big((D_Su_1+D_Su_2)\cap V(D\otimes J)\big)=2r_*-4 .         \tag{10}
$$

In the first count the whole two-dimensional intersection is already on $S$. In the second, the two leakage directions are both present.

**Radial-line obstruction.** Suppose $r_*=3,\ S\cap P_y\ne0$ and $H_1(S)+H_2(S)\subset z\otimes J$ for a line $z\subset D$ at general flags. We show this is impossible. Only (7), the physical overlap, the data on $F,E$, and the eigenword exclusion are needed here.

The planes $\operatorname{im}P=S\cap\ker l_1$ and $\operatorname{im}T=S\cap\ker l_2$ meet on the line $S\cap P_y=\langle M_0\rangle$. The two preimages of $M_0$ are independent, so $H_1(M_0),H_2(M_0)$ are independent vectors in $z\otimes J$. The evaluation map on $E$ at this radial direction has rank at most two. Otherwise contract both paired inputs of $U_b$ with a nonzero covector on $D$ killing $z$. Their rows now lie in an evaluation kernel of dimension at most one. A nontrivial combination of the paired inputs would have joint column rank at most one, impossible.

General radial evaluation has rank three, so there are only finitely many such directions in $\mathbb P(P_y)$. Thus $M_0$ is fixed projectively as $D$ varies in $Y$. By §2 evaluation at $M_0$ is injective on $F$. Its image must be all of $Y\otimes J_2$ for a fixed row plane $J_2$, by the dimensions. Each $U_b$ then has image $z\otimes J_2$. Distinct $U_b$'s are disjoint, so the resulting column lines $z$ are dense in $\mathbb P(Y)$.

Write the other radial evaluation as a linear map $T_0:Y\otimes J_2\to Y\otimes J$ in these coordinates. For general $z$ the columns of $z\otimes J_2$ and $T_0(z\otimes J_2)$ together span a plane. The upper bound holds everywhere by minors, and the lower bound holds everywhere by absence of pure pairs. Taking its annihilator defines a morphism $\mathbb P(Y)\to\mathbb P(Y^*)$, locally by nonvanishing two-minors. Represent it by homogeneous forms $p_1,p_2,p_3$ of the same degree without common projective zeros. Then $\sum z_i p_i(z)=0$. Constant forms cannot work. In degree one the matrix is alternating and singular in odd dimension. In degree at least two these forms constitute a homogeneous system of parameters of the polynomial ring, hence a regular sequence. Reducing the relation modulo $(p_1,p_2)$ gives $z_3\in(p_1,p_2)$, contradicting degree. This proves the obstruction.

## 6. A fixed output plane and the anchor restrictions

Assume for fixed general $Y$ that $\operatorname{im}G_b=\mathcal C$ is a fixed two-space. In particular $\mathcal C_j\subset\mathcal C$ in (9). For $t\in K^*$ put

$$
F_t(C)=(C^t At,C^t Nt)\in J\oplus J,\qquad C\in\mathcal C .
$$

Then

$$
F_t(\mathcal C)\subset F_y(\mathcal C)
                                  \quad(t\in K^*).                 \tag{11}
$$

In fact take a lift $t$ of $b$ and in (9) contract the $D$ factor against a functional taking value one on $z_j$. The result is $C_{3-j}\otimes t+C'\otimes y\in X\otimes J$ with $C'\in\mathcal C$. The two anchor equations give $F_t(C_{3-j})=-F_y(C')$. As the two $C_j$ span $\mathcal C$ and $b$ varies, this proves (11).

The combined first supports of $(i\otimes H_j)Q$ in $i(X)$ span $i(S)$ by (3), since the images of $H_1^*,H_2^*$ span $X^*$. Thus by (8)

$$
s(S)=\Lambda:=\sum_{C\in\mathcal C}\operatorname{im}C .
                                                                    \tag{12}
$$

Let $J'\subset J$ be the span of the rows of $\mathcal C$. Every $H_j(S)$ lies in $D\otimes J'$ by (9).

### Noninjective $F_y$

The rank of $F_y|_{\mathcal C}$ cannot be zero by (11) and full combined anchor image. If it is one, write

$$
F_t(C)=\lambda_C(t)(v_1,v_2).
$$

The map $C\mapsto\lambda_C$ is injective, again by full combined anchor image. If $v_1,v_2$ are independent, take a basis $C_i$ of $\mathcal C$. Each $C_i=a_{i1}\otimes v_1+a_{i2}\otimes v_2$ by full combined image. Under $(A^t,N^t)$ the two columns $a_{i1},a_{i2}$ go respectively to $(\lambda_{C_i},0),(0,\lambda_{C_i})$. The four columns therefore form a basis of $O$. Every pencil member now has rank at most two, a contradiction.

Thus $v_1,v_2$ lie on a single line $\langle v\rangle$ and $\mathcal C=\Lambda\otimes v$ with $\dim\Lambda=2$. Since $\ker H_j$ has dimension at most one by faithfulness and (7), the inclusion $H_j(S)\subset D\otimes v$ forces $r_*=3$. By (12), $S\cap P_y$ is a line. It lies in $\Lambda\otimes y$ by (9) and (3). The subspace of $\Lambda\otimes y$ satisfying the anchor equations has dimension one by the rank-one hypothesis on $F_y$, so this line $\langle M_0\rangle$ is fixed for this $Y$. Now two distinct general multiplier spaces $U_b$ give four independent words. Their evaluations at $M_0$ are still independent by §2 but lie in $Y\otimes v$ of dimension three. This excludes the noninjective case.

## 7. Injective $F_y$ and a three-dimensional graph

Suppose $F_y|_{\mathcal C}$ is injective. Define

$$
B_t=(F_y|_{\mathcal C})^{-1}F_t|_{\mathcal C}:
             \mathcal C\to\mathcal C,\qquad B_y=1.
$$

Use a fixed linear section taking $b$ to $t\in K^*$. In (9) restriction to $Y$ determines the entire tensor, since $C'\otimes y\in X\otimes J$ with $C'\in\mathcal C$ forces $C'=0$. Thus

$$
(i\otimes H_j)Q=
             \big(C_{3-j}\otimes t-B_t(C_{3-j})\otimes y\big)
                       \otimes z_j .                               \tag{13}
$$

The common physical two-space of §5 implies $z_1,z_2$ are proportional, with common direction $z$. Consequently $H_1(S)+H_2(S)=z\otimes J'$. The inclusion follows from (13), and equality follows by restricting to $Y$ there and using both outputs. For $r_*=3$ and $S\cap P_y\ne0$, the radial-line obstruction applies.

If $r_*=4$, (10) forces $J'=J$. The four component rows of a basis of the paired row space $F_y(\mathcal C)$ span $J'$ by (11) and full combined anchor image. They are therefore independent. If some $t\mapsto F_t(C)$ filled this paired row space, the corresponding $C$ would have rank four. But then $t\mapsto F_t(C)$ would have rank at least three because a pencil member does. Hence these maps all have rank at most one. They do not have a common image line, since $F_y$ is injective on $\mathcal C$. They consequently have a common source functional, so $F_t(C)=\lambda(t) F_y(C)$ with $\lambda(y)=1$. By (13) and (3), $S$ consists of matrices with right factor $t-\lambda(t)y$. This subspace of $X$ has dimension two by the independence at the start of §1, a contradiction.

There remains $r_*=3,\ S\cap P_y=0$. By (12) the map $s:S\to\Lambda$ is an isomorphism. Taking all the columns of (13) now gives

$$
S=S_b=\{a t^t-(R_b a)y^t:a\in\Lambda\},\qquad
      R_b C=B_t(C)\quad(C\in\mathcal C)                           \tag{14}
$$

for an endomorphism $R_b$ of $\Lambda$. Indeed the $t$-column $a$ uniquely determines the $y$-column, and all the latter columns lie in $\Lambda$. The second equation determines $R_b$ on three fixed independent columns chosen from a fixed basis of $\mathcal C$, so $R_b$ depends linearly on $b$. The frame in (14) is injective for **every** $b\ne0$, since $t,y$ are independent. It lies in $X$ everywhere by the linear anchor equations. For general $b$, $R_b$ is not scalar, as a right factor $t-\lambda y$ would again allow only two dimensions in $X$.

## 8. The quadratic on this graph is constant

Consider the map

$$
\Lambda\otimes U_b\longrightarrow\mathbb C^{38},\qquad
        a\otimes u\longmapsto D_{a t^t-(R_ba)y^t}u .                \tag{15}
$$

By (10) it has rank four generically. At the generic point of each irreducible curve in the plane of normals, take the limiting multiplier plane as in §2. The rank is at most four by closedness and at least four by faithfulness. Indeed a three-dimensional kernel in a three-by-two tensor product meets its rank-one cone, by the projective dimension theorem. Thus (15) has rank four there too.

The two-dimensional kernel of (15), expressed in a local basis of $U_b$, gives $P,T:\mathbb C^2\to\Lambda$ as in §3. All nonzero pencil combinations are injective by absence of simple tensors in the kernel. Hence $\det(\phi P,\phi T)$ on $\Lambda^*$ is a ternary quadratic of rank three as in (6). Its projective class is independent of the two bases. At general points it is precisely $Q$ in the coordinates of (14), by uniqueness in §3.

Take a primitive homogeneous polynomial representative of this three-by-three symmetric matrix in $b$. Its determinant does not vanish along any curve. At the general point of any curve we may choose regular local bases of $U_b$ and the kernel of (15), since the rank is constant there. These supply a nonsingular representative of the same projective quadratic, and the primitive representative does not vanish identically there. Thus the determinant, a homogeneous form, has degree zero. The quadratic in the frame (14) is constant.

Each first read on (14) is a linear function of $b$ with values in $\Lambda^*$. Its image lies on this fixed nonsingular ternary quadratic cone. Any linear subspace of the cone has dimension at most one. Hence for each label there is a projective line of $b$'s along which the entire corresponding row of (15) is zero, including the possibility of an identically zero row.

We finally show that the image of (15) contains the **fixed two-space** $k(R)$ at general $b$. If $\dim J'\le2$, this follows by counting four dimensions in $V(z\otimes J')+k(R)$. Otherwise choose a nonscalar $R_b$. Left multiplication by $R_b$ on $\mathcal C$ cannot be scalar, since the columns span $\Lambda$. Choose $C$ such that $C,R_bC$ form a basis of $\mathcal C$. Their combined row space equals the row space of $C$, so $\dim J'=3$, and $C$ is invertible between the two three-dimensional spaces in these coordinates. Now $R_b^2 C\in\langle C,R_b C\rangle$ implies $R_b^2\in\langle 1,R_b\rangle$. A nonscalar endomorphism of dimension three satisfying a quadratic has a two-dimensional eigenspace, including the repeated-root case. Hence $\mathcal C$ contains a rank-one matrix $(R_b-\lambda)C$.

At a general flag take a nonzero combination $u$ of the two multipliers giving this rank-one matrix in (13), absorbing the proportionality of the $z_j$'s into the coefficients. By (14), the combined columns of its two lifts in (13) lie on one line of $S$ in the graph coordinates. Hence $H_u(S)$ has dimension one, since $Q:X^*\to S$ is onto. The kernel of $H_u|_S$ has dimension two and maps by $M\mapsto D_Mu$ injectively into $k(R)$, proving the claimed containment.

Because (15) maintains rank four at the general point of every curve, this fixed containment continues there. For each label, apply it on the line where that row vanishes. Every coordinate of every word of $k(R)$ must be zero. This contradicts the independence of the extra quotient lifts and finishes the proof.

## Proof dependencies

The argument after (1) is local to the general flag and its algebraic variations. The support and degree arguments use only exact multiplication and the stated flag hypotheses. The fixed-output-line and moving-output-line alternatives at generic rank one use [the single line argument](../core/one14.md) and [the normal rank-one argument](../core/normal14.md). The two varying-image alternatives at generic rank two use [the alternating argument](../core/alternating14.md) and [the common-line argument](common14.md). The fixed-image alternative is proved in §§6–8 above. For these references their local quadratic, two-root and radial-line inputs are proved in §§2–5 and do not depend on any later exclusion.

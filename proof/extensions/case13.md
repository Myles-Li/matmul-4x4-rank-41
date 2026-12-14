# One extra simultaneous word and $f=e+1$

**Theorem.** In an exact complex formula of length 40 for four-by-four matrix multiplication, take an eligible full-column pencil with 38 active labels as in [the pencil selection theorem](../pencil/selection.md). At a general flag the parameters

$$
n=13,\qquad f=e+1,\qquad e=3,4
$$

are impossible. The proof does not require a prescribed ordinary row dimension $r$ or return dimension $g$.

We use the [physical multiplier proof](physical-extra.md) and the [complementary-minor pole estimate](row-poles.md). This proof includes the possibility of a common null word.

## 1. A simultaneous correction

We recall the notation of the physical multiplier proof. The four-spaces are $K,O,J$, the first input is $M:K\to O$, the second $B\in K\otimes J$, and

$$
W D_M V(B)=MB\quad(M\in L=\langle A,N\rangle^\perp).
$$

Here $D_M=\operatorname{diag}(a_i(M))$ and $V_i,W_i$ are the active second reads and synthesis matrices. The pencil $A,N:K^*\to O^*$ has normal rank at least three, no nonzero member of rank one, and full combined image. For general $y,z$, $Ay,Ny,Az,Nz$ form a basis by [full-column complementarity](case18.md), §1. For general $Y=\ker y$, write $P_y=\{xy^t\in L\}$, of dimension two. The two general radial diagonals on this plane are invertible. Define

$$
\begin{split}
  N_y&=\bigcap_{M\in P_y}\ker WD_M,\qquad
  F=\{u:D_Mu\in V(Y\otimes J)\text{ for }M\in P_y\},\\
  D&=\ker(b:Y\to\mathbb C),\qquad X=\{M\in L:MD=0\},\\
  U_b&=\{u:D_Mu\in V(D\otimes J)\text{ for }M\in P_y\}.
 \end{split}
$$

Two radial evaluations identify $F$ with a paired space of dimension $f$ in $Y\otimes E_{\rm pair}$, where the paired rows span $E_{\rm pair}\subset J\oplus J$ of dimension $e$. Thus $U_b$ is the kernel of contraction by $b$ on $F$, nonzero since $f=e+1$. Every nonzero member has joint columns $D$ by [absence of pure pairs](../pencil/pure.md).

Write $M|_Y=s b^t$ on $X$, where $s\in O$ is arbitrary since $L$ restricts onto $\operatorname{Hom}(Y,O)$. The kernel of $s:X\to O$ is $P_y$, and $\dim X=6$. For every nonzero $u\in U_b$, the map $M\mapsto D_Mu$ on $X$ is injective at general $D$ and at the general point of each relevant divisor, by [the support argument](physical-extra.md), §2. These divisors are those of $\operatorname{Gr}(2,K)$ whose flags reach general $Y$. The same section explains why these loci, including general $D$ with special $Y$ above it, suffice for all curves in the plane of normals at a fixed general $Y$.

For $\Phi(k):M\mapsto WD_M k$ on $L$, choose $k\in N_y$ generating $N_y/V(Y\otimes J)$. This quotient has dimension one. If $\ker\Phi\ne0$, choose a fixed nonzero $k$ in it. This is valid since no nonzero physical word $V(B)$ is in $\ker\Phi$. In fact any nonzero $B$ gives an operator of rank at least four because $M v$ fills $O$ for each nonzero $v\in K$. Otherwise choose $k$ rationally in $y$ by linear equations. The operator $\Phi(k)$ factors through $M|_Y$, so on $X$ it has the form $K_b(s)$, linear in $b$ and $s$.

For $u\in U_b$, commutation with both radial diagonals gives $D_Mu\in N_y$ for $M\in X$. Write $D_Mu=V(H(M))+\alpha(s)k$ with $H(M)\in Y\otimes J$. Both $\alpha$ and $t(s)=b^tH(M)$ vanish on the radial plane, so depend only on $s$. Exchange gives

$$
s't(s)+\alpha(s)K_b(s')=s t(s')+\alpha(s')K_b(s).
$$

For a general flag the [physical multiplier obstruction](physical-extra.md) forces $\alpha\ne0$ when $u\ne0$, since otherwise $t=0$ by independent $s,s'$. Taking two independent vectors in $\ker\alpha$ shows $t=\alpha v_b$ for a row $v_b$, and $K_b(s)+s v_b$ then has rank at most one as a function of $s$.

The row $v_b$ is unique, because a nonzero $s\mapsto s v$ has rank four. Comparing at $b,b',b+b'$ shows additivity on general triples, since the difference would have rank at most three. Homogeneity follows from uniqueness. More explicitly, choose a rational section $u$ of the multiplier space on a constant-rank chart so that $v_b$ is rational. Using a fixed general basis of three normals and applying the addition identity at general partial sums shows that $v_b$ is linear. Add $V(B_0)$ to $k$ with $b^t B_0=v_b$ for every $b$. We now have one corrected $k=k_y$ valid for the entire $Y$, with $K_b$ of rank at most one everywhere. In the common-null-word case no correction is needed.

The family $K_b$ is zero, has a common image line, or has a common source functional, by adding two rank-one maps. Hence on $X$, in the nonzero cases,

$$
K_b(s)=\varphi_y(M) C_y,\qquad
     \begin{cases}
     \varphi_y(M)=\ell(M|_Y),& C_y=C_*,\\
     \varphi_y(M)=\lambda(s),& C_y=B_*(b)
     \end{cases}                                                   \tag{1}
$$

with $\ell,\lambda,B_*$ linear on their respective spaces. The notation $C_y,\varphi_y$ allows dependence on $D$. The operator $\Phi(k_y)$ on $L$ has rank at most three in all cases. For every $b$ and every $u\in U_b$, the exchange equation now gives $t=0$. Indeed if $\alpha\ne0$, the argument for $v_b$ and the rank-four test force $v_b=0$, and $\alpha=0$ is immediate. Thus

$$
\begin{split}
 D_Mu&=V H^u(M)+\alpha^u(M) k_y,\qquad H^u(M)\in D\otimes J,\\
 W D_M^2u&=\alpha^u(M) K_b(s).                                   \tag{2}
 \end{split}
$$

Whenever $K_b\ne0$, exchange forces $\alpha^u$ proportional to $\varphi_y$, allowing zero at special points.

## 2. All 21 squares on the support

Take a rational nonzero $u_y\in U_b$ at the general flag, with support $I$ constant on an open set. Write $H_y=H^{u_y}$. In the nonzero operator case write $\alpha^{u_y}=\tau_y\varphi_y$, with $\tau_y\ne0$. In the zero operator case set $\varphi_y=\alpha^{u_y}$, $\tau_y=1$, $C_y=0$. In all cases $\varphi_y\ne0$ and vanishes on $P_y$.

Suppose $Q\in\operatorname{Sym}^2 X$ annihilates $(a_i|_X)^2$ on $I$. For fixed $Y$ vary $b$ with $s$ fixed and $\dot M|_Y=s\dot b^t$. Differentiating the second equation in (2) and pairing with $Q$ gives

$$
Q(s,\dot b^t H_y)=0                       \tag{3}
$$

entrywise. To check this, the term containing $\dot u_y$ vanishes by fixed support. Half the cross term is $s\dot b^t H_y(M)+\tau_y\varphi_y(M)\Phi(k_y)(\dot M)$. If $K_b$ is generically nonzero, (2) first gives $Q(\varphi_y,\varphi_y)=0$. In the first form of (1) the extra cross term cancels the derivative of $\varphi_y^2$ after division by two. In the second form $s$ is fixed and all additional terms contain $\varphi_y^2$. In the zero case there is no extra term.

The coordinate forms of $s$ span $P_y^\perp$ in $X^*$, so (3) says $Q(P_y^\perp)\subset\ker H_y$, of dimension at most one by faithfulness and (2). Fix general $D$ and let $y$ vary in $\mathbb P(D^\perp)$. The relation space is unchanged because $I$ is fixed. For $d_Q=\operatorname{rank}Q$, symmetry now gives $\dim(\operatorname{im}Q\cap P_y)\ge d_Q-1$. Two distinct $P_y$'s are disjoint, so $d_Q\le2$. At rank two the projective line of $\operatorname{im}Q$ contains infinitely many rank-one points, so all its matrices have rank at most one. Their right factors vary, forcing a common nonzero left factor annihilating $Ay,Ny,Az,Nz$ for general independent $y,z\in D^\perp$. This violates complementarity. Rank one is impossible because the first reads on $I$ separate $X$ by faithfulness. Thus

$$
\langle (a_i|_X)^2:i\in I\rangle
                               =\operatorname{Sym}^2 X^*.          \tag{4}
$$


## 3. A fixed exceptional group of labels

First, $U_b$ has dimension one generically. Otherwise take an independent multiplier $u'$ at the same flag. The two faithful five-spaces obtained by restricting to the respective kernels of the extra coefficients in (2) lie in the same eight-space $V(D\otimes J)$. Take two independent common vectors, giving injections $P,T:\mathbb C^2\to X$ with $D_{Pa}u_y=D_{Ta}u'$. The determinant of the rows $\phi P,\phi T$ vanishes at every $\phi=a_i|_X,\ i\in I$, hence identically by (4). The maps $\phi\mapsto\phi P,\phi\mapsto\phi T$ are proportional by comparison on two independent images and their sum. Thus $T=cP$, which violates faithfulness of $u_y-cu'$.

For fixed general $D$ compare two general $y,z\in\mathbb P(D^\perp)$. The radial planes $P_y$ span $X$. In fact three distinct such planes are in direct sum. In coordinates $y,z$, a radial matrix with right factor $a y+b z$, $ab\ne0$, can be in $P_y+P_z$ only if its left factor annihilates $Ay,Ny,Az,Nz$. This forces it to vanish. Therefore the lines $[\varphi_y]$ are not constant, as $\varphi_y$ kills $P_y$. General $\varphi_y,\varphi_z$ are independent. Also $u_y,u_z$ are not proportional. For nonzero operators this follows from (2) and their two distinct square directions. For the common null word, proportional words would have proportional extra coefficients in the same direct sum $V(D\otimes J)+\langle k\rangle$.

Apply the two-common-vector comparison to $u_y,u_z$ on their respective five-spaces. Again $T=cP$. This time

$$
v=u_y-c u_z\ne0,\qquad D_M v=0
                        \text{ for a two-space of }M\in X.
$$

Choose everything rationally on an open set of pairs of flags, fixing $G=\operatorname{supp}v$ there. Let $K_G$ be the total column space of physical inputs supported on $G$ in the active second reads. Some nonzero $M$ kills $D+K_G$. Since $D$ is general and the possible $K_G$'s are finite, $\dim K_G\le1$ and $D\cap K_G=0$. On $\ker\varphi_y\cap\ker\varphi_z$, $D_Mv$ is physical, with columns in $D$ and support in $G$, so it vanishes. Hence

$$
E_D:=\langle a_i|_X:i\in G\rangle
                                    \subset\langle\varphi_y,\varphi_z\rangle .
                                                                   \tag{5}
$$

In particular all these reads are proportional on $P_y$, where each is nonzero by choice of a good radial basis. This holds at general $y$ for the same label set.

No nonzero physical word can be supported on $G$. Otherwise choose a fixed such input $B$. For general radial matrices $M_1,M_2$, proportionality gives $D_{M_2}V(B)=\mu D_{M_1}V(B)$. Decoding yields $y^t B=0$ for general $y$, impossible. Thus

$$
V(K\otimes J)\cap\mathbb C^G=0.          \tag{6}
$$

Choose $M\in\ker\varphi_z$ with $\varphi_y(M)\ne0$. From $D_Mv$, $k_y$ has a representative supported on $G$ modulo $V(D\otimes J)$. Such a representative modulo the full physical space is unique by (6). Fix $y$ and vary $D\subset Y$. The same representative differs from $k_y$ by an element in the intersection of all $V(D\otimes J)$, which is zero. Hence $k_y$ itself is supported on $G$.

Subtracting (2) for the two flags and using (6) now gives $H_y=c H_z$. Outside $G$ their multipliers agree up to the same scalar. Because of (4) and (5) there is a fixed $i\in I\setminus G$. Normalize its multiplier coordinate to one. We obtain a common $H:X\to D\otimes J$ and common coordinates $u_i$ off $G$, depending only on $D$. In particular this data is rational on a general Grassmann chart by choosing a rational $y$ above $D$. A fixed generic support of $k_y$ must equal $G$, since any missing $i\in G$ would give $v_i a_i|_X=0$ by (2) for the two flags. Also $G\subset I$ by the definition of the difference.

On $G$ the two radial diagonals are proportional. Thus applying one inverse radial diagonal to $\ker W_G$ puts it in $N_y$ with support in $G$. By (6) and $n=13$, its dimension is at most one. The vector $D_{M_1}k_y$ gives a nonzero relation, so

$$
\ker W_G=\langle\gamma\rangle,\qquad
                        \gamma_i\ne0\quad(i\in G).                 \tag{7}
$$

If $\Phi(k_y)\ne0$, both $\varphi_y$ and $\varphi_z$ belong to $E_D$ by evaluating the supported operators on $X$, so (5) is equality. If $\Phi(k)=0$, the full support of $k$ and (7) make the first reads on $G$ proportional on all of $L$. Write $g_0=\dim E_D$ at general $D$, respectively two or one.

## 4. Injectivity of the physical part along divisors

We use the open conditions on $Y$ with (2), (6), (7) and the stated support of $k_y$ now fixed. For every plane $D\subset Y$, the rank of the group reads on $X$ is at most two and at least one by radial evaluation. At rank two $\Phi(k_y)|_X\ne0$, since $k_y$ has full support on $G$ and (7) holds. Hence $\alpha^u\in E_D$ for all multipliers there. At rank one we may have to add $\alpha^u$ as one further condition.

We claim $H^u$ in (2) is injective for each nonzero $u\in U_b$ at the general points specified in §1. Set $I_0=\operatorname{supp}u\setminus G$, with $K_{I_0}$ defined as before. If $0\ne M_0\in\ker H^u$, all $a_i(M_0)$ vanish on $I_0$, so $M_0$ kills $D+K_{I_0}$. In $X$ impose vanishing of the group reads and $\alpha^u$, leaving at least four dimensions. On this subspace $H^u$ is injective by faithfulness in (2), and its values lie in $(D\cap K_{I_0})\otimes J$.

A general plane, or a general plane in a three-dimensional irreducible family, cannot contain a fixed line or lie in a fixed three-space. Thus the conditions $D+K_{I_0}\ne K,\ D\cap K_{I_0}\ne0$ force $\dim K_{I_0}=2$, and $D$ is general on the Schubert divisor of planes meeting $K_{I_0}$. Here and below the support is fixed on a dense family by finiteness. Writing $z=D\cap K_{I_0}$, the image just found is all of $z\otimes J$. As $D$ varies on this divisor, $z$ fills the projective line in $K_{I_0}$. All active second reads outside $I_0$ therefore kill $K_{I_0}\otimes J$. The [support-plane cap](../rectangles/rectangle-bounds.md) allows at most eight such labels.

Now $M_0=x t^t$, where $[t]=(D+K_{I_0})^\perp$ varies over a dense part of $\mathbb P(K_{I_0}^\perp)$. The first reads of $M_0$ can activate only the at most eight labels just found. Both original anchors vanish, since $M_0\in L$. Take the active subset for $M_0$ fixed on a dense family. Its second reads must detect $t^t B$ for arbitrary $B$ and varying $t$, requiring rank at least eight. Thus exactly eight labels are used, with independent second reads. For a single such $M_0$ the product image is $x\otimes J$, so independence of the second reads puts all eight output matrices on this one column direction. This violates the [five-label cap](../pencil/rectangle32.md), proving the claim.

The intrinsic projective map $H$ of §3 extends near the generic point of any relevant divisor by clearing common factors on a Grassmann chart. Its representative stays nonzero there. At any good radial flag over that point, recover a word by $u=D_{M_1}^{-1}V H(M_1)$, using a local regular radial frame. The other radial identity and (2) with physical part equal to $H$ hold by continuation. To see this, split $N_y=V(Y\otimes J)\oplus\langle k_y\rangle$ locally on the open set of good hyperplanes. The equality of the physical components holds at general flags and all terms are regular near the chosen point. Since $H\ne0$, $u\ne0$. Thus $H$ is still injective by the preceding claim. The same extension argument applies at a general $D$ and a special good hyperplane through it.

## 5. No jump of the multiplier line along a curve

Let $\mathcal Z\subset\operatorname{Sym}^2 X$ annihilate every active first-read square at a general point of a relevant divisor. We show $\dim\mathcal Z\le1$. For the general plane this already follows from (4). At the divisor, use the local $H,u$ above and fix a general $Y$ through $D$. With $s$ fixed, write $\alpha(s)=\alpha^u(M)$. By (2),

$$
\alpha(s)K_b(s')=\alpha(s')K_b(s),\qquad
                    W D_M^2 u=\alpha(s)K_b(s).
$$

Differentiate the second identity in $b$ and pair with any $Q\in\mathcal Z$. The term with $\dot u$ is killed because all 38 squares are used. With the same convention as in (3),

$$
2Q(s,\dot b^t H(M))
               =Q(\dot\alpha(s),K_b(s))-Q(\alpha(s),K_{\dot b}(s)).
                                                                    \tag{8}
$$

When $K_b\ne0$, write $\alpha=\tau\varphi_y$ locally, allowing $\tau=0$ at the point. In the first form in (1) the two terms containing $\tau\dot\varphi_y$ cancel by symmetry. In the second form $\varphi_y$ is constant in these coordinates. Thus the right side vanishes after the single extra condition $Q(\varphi_y,\varphi_y)=0$, including the case $\tau=0$. When $K_b=0$, the first term vanishes and the differentiated exchange identity gives $\alpha(s)K_{\dot b}(s')=\alpha(s')K_{\dot b}(s)$. The second term therefore vanishes after at most the one condition $Q(\alpha,\alpha)=0$.

By injectivity of $H$, in either case the remaining $Q$'s satisfy $Q(P_y^\perp)=0$, or $Q\in\operatorname{Sym}^2P_y$. For every general $y$ through this $D$, $\mathcal Z\cap\operatorname{Sym}^2 P_y$ therefore has codimension at most one in $\mathcal Z$. Two distinct radial planes are disjoint, so $\dim\mathcal Z\le2$. If equality held, its projective line would contain infinitely many distinct points of rank at most two, hence consist entirely of such points. Rank one is impossible by separation of $X$ by the active reads. Two rank-two tensors respectively supported in two disjoint radial planes sum to rank four, a contradiction. This proves the asserted bound.

Suppose two independent multipliers $u,v$ occur at one of the general points under consideration. Their two faithful six-spaces in $V(D\otimes J)+\langle k_y\rangle$ have combined dimension $a$. Write $a_0$ for the dimension after projection to the physical part. Then

$$
7\le a_0\le8,\qquad a_0\le a\le a_0+1.
$$

Indeed every nonzero pencil combination of $H^u,H^v$ is injective by §4, so they cannot have the same six-dimensional image. The $12-a$ common vectors give $\binom{12-a}{2}$ independent quadratics vanishing on the union of supports, by [the skew-matrix argument](physical-extra.md), §4.

If $a_0=8$, no label outside $G$ can be missed since a fixed nonzero second read cannot kill $D\otimes J$ in a three-dimensional family. If $a_0=7$, the missed reads outside $G$ have restriction of rank at most one on $D\otimes J$. The [rank-one count](physical-extra.md), §3, gives at most five. In fact at most four can occur. Proportional reads of rank at least two have multiplicity at most two. In the common row-line case $V_i(B)=q_i Bv$, the $q_i$ span at most two dimensions. Otherwise their restrictions would have rank at least two on general members of the family, since a plane containing a fixed line varies in dimension at most two. Five such labels would force their other factors to span four dimensions by [the line-count lemma](../pencil/rectangle32.md) §6.

If $a=a_0+1$ the combined image contains $k_y$, so no group label is missed. If $a=a_0$, vanishing on the missed group labels adds at most three conditions because their first reads on $X$ span at most two dimensions. This gives the counts

| $a_0$ | $a$ | Common dimension | Independent quadratics | Additional conditions at most | Remaining at least |
|---|---|---|---|---|---|
| 8 | 9 | 3 | 3 | 0 | 3 |
| 8 | 8 | 4 | 6 | 3 | 3 |
| 7 | 8 | 4 | 6 | 4 | 2 |
| 7 | 7 | 5 | 10 | 7 | 3 |

Each row contradicts $\dim\mathcal Z\le1$. We have proved that at fixed general $Y$ the space $U_b$ is a line at the general point of the parameter plane and at the general point of every curve in it.

## 6. Degrees, spanning and the fixed group

At fixed general $Y$ take the signed maximal minors of the $e$-by-$(e+1)$ matrix of contraction $F\to E_{\rm pair}$ by $b$. They have no common factor by §5, so their embedding in the 38 labels gives a primitive polynomial word $u=(u_i)$ of degree $e$. Its values span $F$. Indeed a constant relation on the signed minors lies over the fraction field in the row span of the contraction matrix. Its unique coefficient row is regular at each irreducible polynomial, since some maximal minor is a unit there. Hence this row is polynomial, and a combination of homogeneous linear rows cannot yield a nonzero constant row.

Use the two constant and four linear frame elements $M_l$ of $X$ from [the physical multiplier proof](physical-extra.md), §5, of degrees $\delta_l=0,0,1,1,1,1$. Take the physical parts $H_l=H^u(M_l)$ through the fixed splitting in (2). They are polynomial of degrees $e+\delta_l$, independent generically and at the general point of each curve by §4. At general $D$ this $H^u$ differs from the intrinsic $H$ in §3 only by a common scalar. We use the polynomial normalization for degree calculations, and the intrinsic normalization when varying the hyperplane over $D$. The parity argument of [the physical proof](physical-extra.md), §5, applies unchanged, so the general combined row space is all of $J$.

Put

$$
t=|G|,\qquad z=38-|I|,\qquad
  \mathcal A=I\setminus G,\qquad
  d=16-\operatorname{rank} W_{G^c}.
$$

Complements refer to the 38 active labels. For $\ell_i=V_i H$ on $X$ we have

$$
\ell_i=u_i a_i\quad(i\notin G),\qquad
             \ell_i=u_i a_i-\alpha^u (k_y)_i\quad(i\in G),        \tag{9}
$$

using consistent normalizations of $H,u$. On $G$ each $a_i\wedge\ell_i\ne0$, since $a_i$ does not vanish identically on $P_y$, whereas $\alpha^u$ does. When $g_0=2$, $\ell_i\in E_D$ on $G$ by §3. Also

$$
\sum_i W_i a_i(M)\ell_i(M')=MH(M')=0
                                 \quad(M,M'\in X).
$$

Antisymmetrizing and applying (7) gives, for $g_0=2$,

$$
a_i\wedge\ell_i=\gamma_i\omega_D\quad(i\in G),
                             \quad 0\ne\omega_D\in\bigwedge^2 E_D. \tag{10}
$$


## 7. At most five exceptional labels

The first reads on $G$, restricted to $L$, span at most four dimensions because $\Phi(k_y)$ has rank at most three, $k_y$ is nonzero at every group label, and $\dim\ker W_G=1$. For $g_0=1$ they span just one dimension by §3.

If $d>0$, any nonzero test $C$ annihilating $W_{G^c}$ requires at most four independent first reads on $L$. A test of matrix rank at least two requires at least $8-2=6$, by restricting the first input to codimension two. Hence $C=c\otimes v$ with $c\in O^*,v\in J^*$ nonzero. It requires exactly four first reads since $c^t L=K^*$. Thus $g_0=2$, and

$$
\langle a_i|_L:i\in G\rangle=(c\otimes K)|_L.
                                                                    \tag{11}
$$

Two different projective $c$'s would again require at least six dimensions. All the missing tests therefore form $c\otimes V_d$ with $V_d\subset J^*$ of dimension $d$.

Put $X_0=E_D^\perp\subset X$. Under (11) this is $\{M\in X:c^t M=0\}$. By (9), $\ell_i$ vanishes on $X_0$ for $i\in G$. For every $M\in X_0,\ M'\in L,\ v\in V_d$ it follows that $c^t M'H(M)v=0$, so

$$
H(X_0)\subset D\otimes V_d^\perp.
$$

On $X_0$ we may take one constant radial basis element and three linear elements in $b$. Indeed $c^t x$ does not vanish identically on the left factors of $P_y$, by (11) and nonvanishing of the group reads there. Lift $s b^t$ for $s$ in a basis of $\ker c^t$, then correct the remaining component of $c^t M$ along one fixed radial matrix. This gives a frame everywhere on the plane of normals. It extends to a frame of $X$ by one constant and one linear element.

Since $H$ is injective, $d\le2$. At $d=2$ the inclusion is equality. On a general line in the plane of normals the frame image of $X_0$ has Plücker degree $e+3(e+1)=4e+3$ by §4. The tensor product on the right has degree two, impossible. Hence $d\le1$, and $d=0$ when $g_0=1$.

Consider products $a(M)\odot a(M')$ on $\mathcal A$, where $M\in X_0,\ M'\in X$ and $\odot$ denotes coordinatewise product. By (9) these lie in

$$
\ker(W_{\mathcal A}\operatorname{diag}(u|_{\mathcal A})),
$$

using the **full** output since $a_i(M)=0$ on $G$. They span $21-\binom{g_0+1}{2}$ dimensions. Indeed the symmetric products with one factor in $X_0$ have this dimension, and their evaluations on $I$ are injective by (4). All those evaluations on $G$ vanish. Dropping $z$ labels from $G^c$ can lose at most $z$ output dimensions, so

$$
38-z-t\ \ge\ 21-\binom{g_0+1}{2}+16-d-z .
$$

Consequently

$$
t\le 4+d\le5\quad(g_0=2),\qquad
              t\le2\quad(g_0=1).                                  \tag{12}
$$

This count applies before proving visibility of every active label.

## 8. At most one square relation outside the group

Let $\rho$ be the dimension of the space $\mathcal Q\subset\operatorname{Sym}^2 X$ of tensors $Q$ annihilating the first-read squares on $\mathcal A$. Restriction to $E_D$ determines $Q$ by (4). Thus $\rho\le1$ if $g_0=1$. Suppose $g_0=2$. Applying $Q$ to the identity just before (10) gives

$$
Q(a_i,\ell_i)=c_Q\gamma_i\quad(i\in G).
                                                                    \tag{13}
$$

The terms outside $G$ disappear by (9). Add a suitable multiple of the alternating form on $E_D$ dual to $\omega_D$ to $Q|_{E_D}$, making the result vanish on all $a_i\otimes\ell_i$ for $i\in G$, by (10) and (13). This gives a linear injection into the space of such bilinear forms, since the symmetric part recovers the restriction. As the $a_i$ span $E_D$ and all $\ell_i\ne0$, at least two of those tensors are independent. Hence $\rho\le2$.

We exclude equality by differentiating the intrinsic $H$ on the full Grassmannian. Write $U=K/D$ and $i_X:X\hookrightarrow O\otimes U^*$ for the inclusion. In a local frame of $X$, along an arbitrary tangent $T:D\to U$, the derivative has $\dot M|_D=-i_X(M)T$. For $Q\in\mathcal Q$,

$$
2[i_X T H](Q)=
          \sum_{j\in G} W_j\big\{Q(a_j,\dot\ell_j)-Q(\dot a_j,\ell_j)\big\}.
                                                                    \tag{14}
$$

The left side pairs the $U^*\otimes D$ factors of $(i_X\otimes H)Q$ with $T$. To check the formula, $\sum_j W_j\dot a_j(M)\ell_j(M')=\dot M H(M')=-i_X(M)T H(M')$ and differentiating the zero product $MH(M')$ gives the opposite sign for the other half. Outside $G$ the difference contracts to $\dot u_j Q(a_j,a_j)=0$, including permanently absent coordinates. Both $i_X,H$ are injective, so a zero right side for every $T$ forces $Q=0$.

If $\rho=2$, the $a_j\otimes\ell_j$ on $G$ span precisely two dimensions. Either all $\ell_j$ are proportional, or there are exactly two projective tensor directions. Indeed choose two with independent left factors. If their right factors are independent, every combination with both coefficients nonzero has rank two. The finite grouping can be fixed on an open set.

In the first case choose a rational basis $a,\ell$ of $E_D$ with $\ell$ on the common right line and $a\wedge\ell=\omega_D$. Use a frame of $X$ in which this basis has constant coordinates. Then

$$
a_j=s_j(a+h_j\ell),\qquad
                  \ell_j=(\gamma_j/s_j)\ell.
$$

At least two $h_j$'s differ. Equation (13) gives $Q(\ell,\ell)=0,\ Q(a,\ell)=c_Q$. For a nonzero $Q$ in the kernel of $Q\mapsto c_Q$ both terms in every summand of (14) vanish. This is impossible.

In the second case split $G=G_1\sqcup G_2$ by the two tensor directions. Ratios of the $a_j$ within a group are constant, since two independent first reads on $L$ stay independent on general $X$, as proved in [the pole estimate](row-poles.md), §3. By (10) we may write

$$
a_j=s_j a^{(d)},\qquad
               \ell_j=(\gamma_j/s_j)\ell^{(d)}\quad(j\in G_d)
$$

with $s_j$ nonzero constants. The right side of (14) is then on the fixed line generated by

$$
C=\sum_{j\in G_1}\gamma_jW_j
                    =-\sum_{j\in G_2}\gamma_jW_j\ne0.
$$

Nonvanishing follows from (7). Thus after reordering factors

$$
(i_X\otimes H)Q=C\otimes N_Q,\qquad
                             N_Q\in U^*\otimes D,
$$

with $Q\mapsto N_Q$ linear and injective. If any $N_Q$ had rank two, we would have $(\operatorname{im}C)\otimes U^*\subset i_X(X)$, impossible by independence of $Ay,Ny,Az,Nz$ for a basis $y,z$ of $U^*$. The two-space of $N_Q$'s therefore has a common left or right factor. Its nonzero elements then have one support fixed and the other varying. The corresponding supports of $(i_X\otimes H)Q$ are $i_X(\operatorname{im}Q)$ and $H(\operatorname{im}Q)$ because $Q$ is symmetric. Injectivity of both maps makes this impossible. We have proved

$$
\rho\le1.                        \tag{15}
$$


## 9. Visibility and the cost of the single relation

Project outputs modulo $\operatorname{im}W_G$, and let $W'$ denote the quotient synthesis. Use $Z=W'_{\mathcal A}\operatorname{diag}(u|_{\mathcal A})$, of full row rank $k=17-t$ by (7) and the product span in §6. As in [the physical proof](physical-extra.md), §6, let $\Lambda$ have columns $a(M_l)\odot a(M_j)$ on $\mathcal A$ for $l\le j$, with degrees $d_\nu=\delta_l+\delta_j$ of sum 28. By (9) they belong to $\ker Z$, and

$$
21-\rho=\operatorname{rank}\Lambda
                       \le\dim\ker Z=21-z .
$$

Thus $z\le\rho\le1$ and the hypotheses of [the pole estimate](row-poles.md) all hold. If $z=\rho$, the wedge of independent square columns spanning $\ker Z$ has degree at most 28. Equations (3) of that estimate and (12) yield

$$
12e\le (17-t)e\le28+9(e-3),
$$

impossible for $e=3,4$. Hence $\rho=1,\ z=0$.

Represent the unique relation of $\Lambda$ by primitive homogeneous coordinates $q_\nu$, of degrees $\lambda-d_\nu$ when nonzero. These can be obtained from the signed minors of any twenty independent rows by removing common factors. We have

$$
\lambda\ge2.                      \tag{16}
$$

Otherwise the corresponding intrinsic tensor $Q_D$ would belong to $P_y\odot X$, the span of symmetric products with one factor in $P_y$, since no product of two linear frame elements can occur. The projective tensor is independent of $y$ over fixed $D$ by uniqueness and the fixed set $\mathcal A$. Three distinct general radial planes through $D$ are in direct sum by §3, and the three corresponding subspaces $P_y\odot X$ have zero intersection. This proves (16).

Take the alternatingly signed wedges of all columns of $\Lambda$ except the $\nu$-th. They have the form $q_\nu\Xi$, with $\Xi$ a common nonzero exterior vector of order twenty and polynomial entries of degree $28-\lambda$. Proportionality over the function field follows from the unique relation. Polynomiality follows since the $q_\nu$'s have no common factor.

## 10. Two complementary row planes

We show that the general $H(X)$ contains a radial image $H(M_1)$ and one further image whose rows together span $J$. First $H(M_1)$ has rank two for a general radial element. The two radial evaluations have joint columns $D$. If a general combination had rank one, their rank-one pencil must have a common row line $j(b)$. In that case the rows of the pair span $j(b)\oplus j(b)$, since the columns are independent. As the pairs of the plane multipliers span $F$ by §6, we obtain $E_{\rm pair}=J_0\oplus J_0$, where $J_0$ is the span of the $j(b)$'s. Thus $e=4,\ \dim J_0=2$.

Here is a direct exclusion of this last possibility. The first radial input identifies $F$ with a five-space in $Y\otimes J_0$, so with the kernel of a nonzero linear form $\theta$. Let $P$ give the second radial input in terms of the first. The directions of the first input $u\otimes j$ of the plane multipliers form a two-dimensional irreducible family on the surface $\theta(u,j)=0$ in $\mathbb P(Y)\times\mathbb P(J_0)$. Indeed this input recovers its mate and hence the joint column plane $D$, so the parameter is recovered. The family spans the five-space. If the bilinear form $\theta$ had rank one, the family would lie in one component, whose linear span has dimension at most four. Thus $\theta$ has rank two, and the family is dense in the irreducible surface.

Extend $P$ linearly to $Y\otimes J_0$. For each row $P_k$, the polynomial $j\wedge P_k(u\otimes j)$ vanishes on $\theta(u,j)=0$. It is therefore $\theta(u,j)\ell_k(j)$ for a linear form on $J_0$, identifying $\bigwedge^2 J_0$ with scalars. Choose $v_k$ with $j\wedge v_k=\ell_k(j)$. After subtracting $\theta v_k$ from that row, the row lies on the line of $j$ for every $u,j$, and thus equals $t_k(u)j$ by linearity. Hence on $F$ the mate is given by left multiplication by a fixed endomorphism of $Y$. Choose an eigenvector $u$ and $j\ne0$ with $\theta(u,j)=0$. This gives a forbidden pure pair.

Write $\mathcal H=H(X)$, a six-space in $D\otimes J$ with total row space $J$. If the row plane $R_1$ of a rank-two member meets every other rank-two member's row plane, the image of $\mathcal H$ in $D\otimes(J/R_1)$ has upper rank one. Its dimension is at least two, hence exactly two, and $\mathcal H$ contains $D\otimes R_1$. Since the total row span is four, the quotient image must have a common column line, giving

$$
\mathcal H=D\otimes R_1+z_1\otimes J.
$$

The plane $R_1$ is then unique among row planes $R$ with $D\otimes R\subset\mathcal H$, by projection off $z_1$. If all general radial images failed to have a complementary row plane in $\mathcal H$, their rows would all lie in this one $R_1$. But radial planes together span $X$ by §3, and $H$ is intrinsic up to a scalar. This contradicts full row span. Thus for a general radial $M_1$ the desired pair exists.

At fixed general $Y$, choose $M_j$ completing $M_1$ in this way over the function field. If the other radial image works, take $j=2$. Otherwise take $j=3$ by replacing a linear frame element with a constant linear combination of the four linear elements plus linear multiples of the radial ones. These expressions can realize any value at a general point. They can be completed to a frame of the same degree pattern by extending their nonzero coefficient vector on the four linear elements to an invertible constant matrix.

## 11. Two linear factors in the last column

In fixed coordinates of $Y$ stack rows one and two of $H_1$, followed by rows one and three of $H_j$, in a four-by-four matrix $R$. For each rank-two $H_l$ the unique row relation is $b^tH_l=0$, so these choices give independent pairs at a general point. Write

$$
d_0=\det R\ne0,\qquad m=4e+2\delta_j\le4e+2.
$$

Apply [the adjugate construction](physical-extra.md), (2), on $\mathcal A$, with these four rows, indices $l_a=1,1,j,j$, and outputs lifted through a single fixed linear section of the quotient modulo $\operatorname{im}W_G$. The polynomial columns $P_i$ have degree $m$ and span $\ker Z$ over the function field. Choose one $i$ with $\Xi\wedge P_i\ne0$.

Each coordinate of $\Xi\wedge P_i$ is divisible by $b_2 b_3$. At a general point of $b_3=0$, $R$ has the left kernel vector $(b_1,b_2,0,0)$, and every row of $\operatorname{adj}R$ is proportional to that vector, including the zero adjugate when the rank is at most two. Thus $d_0=0$, the last two correction terms vanish, and the first two lifts in the construction satisfy

$$
(N_{i1}+N_{i2})|_Y=w b^t
$$

for some $w\in O$. Their sum lies in $X$. Both corrections use $M_1$, so $P_i$ belongs to the span of the square columns at this point. Hence $(q_\nu\Xi)\wedge P_i=0$ for every $\nu$, also if the square rank drops. Some $q_\nu$ does not vanish generically on that line, so $b_3\mid\Xi\wedge P_i$. The last two rows give $b_2\mid\Xi\wedge P_i$ in the same fashion. The factors are coprime.

The resulting polynomial representative

$$
\Omega=\frac{\Xi\wedge P_i}{b_2 b_3}
$$

of the kernel Plücker line has degree $28-\lambda+m-2\le26+4e$ by (16). The [pole estimate](row-poles.md) gives

$$
(17-t)e\le26+4e+9(e-3)=13e-1.
$$

Thus $t\ge5$. By (12) only $t=5,\ d=1,\ g_0=2$ remains.

## 12. Five labels force a pole deficit in the full output

Now $G$ has five labels and $\mathcal A=G^c$ has 33. Its outputs have rank 15 and annihilator $\langle c\otimes v\rangle$ as in §7. Write $J_3=\ker v$. By (11) the group first reads on $L$ span $(c\otimes K)|_L$. Only $G$ computes $c^t M Bv$, and $c^t L=K^*$, so its second reads satisfy

$$
\mathcal B:=\langle V_i:i\in G\rangle
                      \supset K^*\otimes v,\qquad \dim\mathcal B\le5. \tag{17}
$$


Use the frame of $X_0$ in §7 with one constant and three linear matrices, completed to $X$ by one constant and one linear matrix. Denote the corresponding first four images under $H$ by the collection $\mathcal H_0$, and all six by $\mathcal H_1$. Each is a matrix of degree $e$ or $e+1$. Their spans have dimensions four and six, respectively, at a general point and at the general point of each curve by §4. The rows of $\mathcal H_0$ lie in $J_3$.

The eighteen square columns having a factor in $X_0$ already form a basis of

$$
\ker(W_{\mathcal A}\operatorname{diag}(u|_{\mathcal A}))
$$

by §7. We now take the actual rank-15 image as target, with no quotient by any group outputs. The sum of column degrees is $28-(0+1+2)=25$ since the omitted symmetric products involve only the last two frame elements. Complementary minors give a nonzero rational factor $F_0$ with

$$
\det\Theta_{\mathcal A\setminus S}
                  =\pm F_0\det W_S\prod_{i\in S}u_i,\quad
                  |S|=15,\qquad\deg F_0=25-15e,                 \tag{18}
$$

where $\Theta$ consists of the eighteen columns. The reduced denominator therefore has degree at least $15e-25$.

For each irreducible pole $p$ and each integer $s\ge1$, set

$$
L_s=\{C\in(O\otimes J)^*:C(W_i)=0
                       \text{ for all }i\in\mathcal A
                         \text{ with }\operatorname{ord}_p u_i<s\},
      \qquad m_s=\dim L_s-1 .
$$

These spaces decrease to $\langle c\otimes v\rangle$, since no coordinate in $\mathcal A$ is identically zero. By (18)

$$
-\operatorname{ord}_p F_0
                                  \le\sum_{s\ge1}m_s.             \tag{19}
$$

Indeed scan the $W_i$ in order of increasing $\operatorname{ord}_p u_i$, taking an element whenever it increases rank. The resulting output basis has exactly $m_s$ elements of order at least $s$ for each $s$. Use this basis in (18).

For $C\in L_s$, the following divisibilities hold.

$$
\begin{array}{ll}
 p^s\mid C(M'H_l),& M'\in L,\quad H_l\in\mathcal H_0,\\
 p^s\mid C(M'H_l),& M'\in L,\ c^t M'=0,\quad H_l\in\mathcal H_1 .
 \end{array}                                                       \tag{20}
$$

Indeed in the expansion $\sum_i C(W_i)a_i(M')V_i(H_l)$ the terms on $\mathcal A$ have the required factors by (9). On $G$, the first line uses $\ell_i|_{X_0}=0$, the second $a_i(M')=0$ from (11).

In the first line of (20), $M'|_Y$ can be any map $Y\to O$. In the second it can be any map $Y\to\ker c^t$, since $Ay,Ny$ are independent modulo $c$ by nonvanishing of $c$ on the radial left factors. Accordingly $p^s$ divides all entries of $H_l w$ for $H_l\in\mathcal H_0$ and any row $w\in J^*$ of $C$, where a row means a contraction in the $O$ slot. It also divides all entries of $H_l w$ for $H_l\in\mathcal H_1$ and any row of $C$ restricted to $\ker c^t$.

## 13. Two budgets for the missing tests

The total row span of $\mathcal H_1$ at the general point is $J$. For $\mathcal H_0$ it is exactly $J_3$. Otherwise its four-dimensional span would be $D\otimes J_2(b)$ for a two-space $J_2(b)$. The Plücker degree on a general line is $4e+3$, whereas this tensor product has even degree $2+2\deg J_2$.

Fix a nonzero determinant $R_0$ of three rows from $\mathcal H_0$ in coordinates on $J_3$. Its degree is at most $3(e+1)$. If some $C\in L_s$ has a row outside $\langle v\rangle$, then $p^s\mid R_0$ by (20), using the nonzero restriction of that row to $J_3$ as one dual basis element. This gives the first budget. For the second, fix a nonzero vector polynomial $H_l v$ from $\mathcal H_1$, possible by the general row span. It has degree at most $e+1$. After removing common factors it must have positive degree, since $b^t H_l v=0$ and no nonzero constant vector is killed by every $b^t$. Therefore the total degree of common factors of its entries is at most $e$.

At a general point of $p=0$, the row dimensions of $\mathcal H_0,\mathcal H_1$ are at least two and three, respectively. By (20) the tests of the form $c\otimes w$ in $L_1$ span at most two dimensions. If the restriction of $L_1$ to $\ker c^t$ is nonzero, (20) gives a fixed direction $v'\in J^*$ with

$$
\langle\mathcal H_1\rangle=D\otimes\ker v',\qquad
             C=c'\otimes v'+c\otimes w\quad(C\in L_1).
$$

The direction is fixed as any nonzero restricted test determines it. Let $T=\{i\in\mathcal A:p\mid u_i\}$. Its second reads kill $D\otimes\ker v'$ by (9). Varying $D$ on the curve and using general $Y$ as in [the pole estimate](row-poles.md), §2, gives $V_i\in K^*\otimes v'$ on $T$. There are only finitely many possibilities for $T,L_1$, and $|T|\le5$.

If there were two independent restrictions to $\ker c^t$, the tests on $M'\in L$ with $c^t M'=0$ would use only $T$. All other outside outputs are annihilated, and all group first reads vanish. The two independent tests modulo $c$ would need at least $8-2=6$ first reads, since on $\operatorname{Hom}(K,\ker c^t)$ they use eight dimensions before the two pencil equations. Thus the restricted tests span at most one dimension. This proves $m_1\le2$.

We claim that $m_1=2$ forces $v'$ proportional to $v$. If not, the rows of $\mathcal H_0$ span the two-space $J_3\cap\ker v'$ at the general point of this pole. The two-dimensional subspace of tests of type $c\otimes w$ in $L_1$ must be $c\otimes\langle v,v'\rangle$ by (20). Choose a further test

$$
C'=c'\otimes v'+c\otimes w,
                                    \qquad c'\notin\langle c\rangle .
$$

Let $\mathcal D$ be the space of second inputs killed by the five group reads. By (17) it is cut out by $Bv=0$ and at most one additional scalar equation. The space $R=\{Bv':B\in\mathcal D\}\subset K$ therefore has dimension at least three.

Only $T$ computes the tests $c^t M' Bv'$ and $C'(M'B)$ for $M'\in L,\ B\in\mathcal D$. The first requires all of $(c\otimes R)|_L$, of dimension $\dim R$. Modulo the full block $(c\otimes K)|_L$, the second adds at least $\dim R-1$ dimensions. Indeed the pencil meets $\langle c,c'\rangle\otimes K$ in dimension at most one, since it has a member of rank at least three. Hence

$$
5\ge |T|\ge2\dim R-1,
$$

giving $\dim R=3,\ |T|=5$. A nonzero $q\in K^*$ annihilating $R$ gives a read $B\mapsto qBv'$ in $\mathcal B$, independent of $K^*\otimes v$. By (17), $\mathcal B\subset K^*\otimes\langle v,v'\rangle$. All five group labels and all five labels of $T$ then lie in one support plane, contradicting the eight-label cap. This proves the claim.

For each $p,s$ with $m_s=1$, use one unit of the first budget if some test in $L_s$ has a row outside $\langle v\rangle$. Otherwise the new test is of the form $c'\otimes v$ with $c'\notin\langle c\rangle$. It uses one unit of the second budget by (20). If $m_s=2$, then $m_1=2$, so the two-dimensional subspace of tests $c\otimes w$ includes $w\notin\langle v\rangle$, using one unit of the first budget. The remaining test has nonzero restriction with row $v'$ proportional to $v$, using one unit of the second budget. At most one unit of each budget is used for any pair $p,s$. Using a budget at level $s$ certifies divisibility by $p^s$ for the corresponding determinant or vector. Weighting by $\deg p$ and summing (19) over all poles, we obtain

$$
15e-25\ \le\ \deg\operatorname{den}(F_0)
                             \ \le\ 3(e+1)+e=4e+3 .
$$

This is false for both $e=3$ and $e=4$, completing the proof.

## Scope and dependencies

The steps at moving planes and at divisors use the full-column orientation of the original 40 terms. The [physical multiplier proof](physical-extra.md) supplies the faithfulness and incidence counts, the exclusion of the physical alternative and the adjugate construction. The [pole estimate](row-poles.md) uses only the data established before each invocation in §§9 and 11. The one-dimensional quotient is treated directly in §1, including the zero-operator possibility. No repair with increased length is used for label counts.

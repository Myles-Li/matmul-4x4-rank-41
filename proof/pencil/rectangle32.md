# The inner-three rectangle and two line bounds

Over $\mathbb C$ the exact bilinear rank of

$$
M B,\quad M\in\mathbb C^{4\times3},
                                 \quad B\in\mathbb C^{3\times4}
$$

is at least 32. At the end we deduce bounds on original coefficients of a forty-term formula in the square format. We use the tangent method described in the [source catalogue](../rectangles/sources.md), the [rectangular appendix](../rectangles/rectangle-bounds.md) and the elementary rank-sum flattening of [Selection](selection.md) §1.

Suppose that 31 terms suffice, splitting nonzero terms proportionally if necessary and counting with multiplicity. All three coefficient spaces are spanned. In each slot the sum of the ranks of its coefficients is at least $4\cdot3\cdot4=48$ by the flattening. Pair matrices by their entries without conjugation. The first coefficients $A_i$ are four by three.

## 1. A bound on terms vanishing together

Let $A,N$ be independent coefficients with $A$ of rank at least two and combined image of dimension at least three. At a general three-column $y$ the vectors $Ay,Ny$ are independent. Indeed two linear maps with everywhere dependent values are proportional or have images in one line, by comparing independent values and their sum. Take $x$ general in $\langle Ay,Ny\rangle^\perp$. The resulting irreducible projective family of $X=xy^t$ has dimension three by solving the two equations over the open set of $y$'s.

Write $t$ for the number of labels vanishing identically on this family. Keep the $n=31-t$ active positions and let $D$ be the invertible diagonal of their first evaluations at a general $X$. Let $V$ be their second evaluation and $W$ their output synthesis. The map $V$ is injective since the $y$'s are general. Write $\operatorname{rank}W=16-l$. At $X$ and along any tangent $X_s=a_s y^t+x b_s^t$ the active formula is exact, since all discarded evaluations vanish there. Denote the tangent diagonal by $D_s$.

The $b_s$ modulo $y$ span two dimensions and the $a_s$ modulo $x$ span at least two. For the latter assertion, the one vertical direction already fills the line in $\langle Ay,Ny\rangle^\perp/\langle x\rangle$. If all $a_s$ stayed in this plane, differentiation of the two equations would give $x^t A=x^t N=0$. At fixed general $y$ this would hold for a dense set in the plane, contradicting the combined image dimension.

Put

$$
\begin{array}{ll}
 U=\{B:y^tB=0\},& \mathcal K=\ker W/D V(U),\\
 U'=\{C:x^tC=0\},& \mathcal K'=\ker V^t/D W^t(U').
 \end{array}
$$

Here $C$ is a four-by-four output test. The pairing $[g,f]=g^t D^{-1} f$ descends to $\mathcal K'\times\mathcal K$. For $y^td=x^te=1$, define

$$
\begin{split}
 f_s(B)&=[D_s V(B)-D V(d b_s^t B)]\in\mathcal K,\\
 g_s(C)&=[D_s W^t(C)-D W^t(e a_s^t C)]\in\mathcal K'.
 \end{split}
$$

The brackets around a vector indicate its class. These formulas are on $U,U'$ respectively. Applying $W,V^t$ verifies membership. Expansion gives

$$
[g_h(C),f_s(B)]-[g_s(C),f_h(B)]
   =(a_s^t C)\cdot(b_h^t B)-(a_h^t C)\cdot(b_s^t B).             \tag{1}
$$

Indeed the first pairing is the contraction of $C$ against $W D_h D^{-1}D_s V(B)$ minus $(a_h^t C)\cdot(b_s^t B)$. The first term is symmetric in $h,s$.

For two general tangents the two derivatives are independent on each side modulo the base direction, so the right side has rank eight. Both terms on the left factor through $\mathcal K$. Thus

$$
4\le\dim\mathcal K=n-24+l,\qquad t-l\le3 .
$$

If $l\ge2$, choose two independent tests vanishing on the active outputs and on $l-2$ further discarded outputs. Their two-space requires at least six terms on the original product. Indeed the matrices have joint row or column support of dimension at least two, so the flattening against the corresponding input has rank at least $3\cdot2$, with three copies from the inner index. Yet only $t-l+2\le5$ positions remain. Consequently $t\le4$. In particular any rank-three coefficient occurs projectively at most three times, by taking it with any independent coefficient.

## 2. Selecting two coefficients

Call a first coefficient high if its rank is at least two. Their number $m$ is at least nine by the rank sum. We seek two high coefficients whose pencil has no nonzero rank-one member, either with one coefficient of rank three or with two rank-two coefficients having distinct image planes and distinct row planes.

If every high coefficient has rank two, there are at least seventeen. Unless a pair differs on both sides, all share an image plane or all share a row plane, by comparing members of two different classes on one side. Setting the two corresponding rows or columns of $M$ to zero leaves at most fourteen terms. The remaining product is a full two-by-three rectangle with four output columns, of cost at least twenty by the appendix, or a full outer product of cost sixteen. For a pair differing on both sides no rank-one combination is possible. Indeed adding a rank-one matrix with both factors outside the respective supports increases the rank by one. Otherwise one support is preserved if the rank stays the same.

Now fix a coefficient $A$ of rank three and suppose no suitable pair exists. Scale each high coefficient to $A+u_i v_i^t$, since every independent high neighbor must have a rank-one combination with $A$. Proportional copies use the zero correction. The nonzero corrections cannot all share a column direction $u$. In the family of §1 for $A$ and one such neighbor, $x^t u=0$ at general $y$. Thus all $m$ labels would vanish, and the case of no nonzero correction is already excluded by the multiplicity bound. Nor can all share a row direction $v^t$. Imposing $M v=0,\ \langle A,M\rangle=0$ would leave at most 22 terms for a hyperplane in four by two, of cost at least 24 by the appendix.

It follows that there are two corrections $u v^t,z w^t$ differing on both sides. Every such pair has the following property. If the two neighbors both have rank two, the columns $u,z$ lie in $\operatorname{im}A$ and we can identify $A$ with the identity in that three-space. Their kernels are along $u,z$, and their images are the kernels of $v^t,w^t$. This would give a suitable rank-two pair. Thus at least one neighbor has rank three and their pencil contains a rank-one member.

The difference of the two corrections has rank two, so the rank-one member can be written

$$
A+\alpha u v^t+(1-\alpha)z w^t,\qquad
                           \alpha\ne0,1.
$$

Writing $A$ as a sum of three rank-one matrices shows $u,z\in\operatorname{im}A$. Taking $A=I$ on that support, the displayed matrix acts as the identity modulo $\langle u,z\rangle$. Its two-dimensional kernel is therefore this plane, so

$$
v^t z=w^t u=0,\qquad
       c=v^t u=-1/\alpha,\qquad d=w^t z=-1/(1-\alpha).            \tag{2}
$$

In particular both traces are nonzero, neither equals $-1$, and each determines the other. All other corrections also have columns in this three-space. Any outside column would differ on both sides from at least one of these two corrections. In this three-space put the two selected corrections in the form $c E_{11},d E_{22}$, using a third basis vector in the common kernel of the rows.

The linear span $D_0$ of the high coefficients must contain $p\otimes\mathbb C^3$ for some nonzero $p$. Otherwise the matrices in $D_0^\perp$ have full combined image, so their products span the sixteen outputs. They include all $x_0 y^t$ with $0\ne x_0\perp\operatorname{im} A$. At a general such point with $j$ active terms, those second reads have rank twelve as $y$ varies. Their outputs have rank at least $16-((31-m)-j)$ because only the low terms contribute on $D_0^\perp$. The matrix rank inequality for their composition gives $4\ge12+16-(31-m)$, a contradiction.

Suppose some correction is a nonzero multiple of $E_{12}$, exchanging the first two coordinates if necessary. Its trace is zero, so by (2) each correction lies in the first row or second column. Positions $(2,1),(3,1)$ vanish, forcing $p$ to be along $e_1$. Thus some correction $e_1 w^t$ has $w_3\ne0$. Comparison with $d E_{22}$ gives $w_2=0$. Any $z e_2^t$ with $z$ outside the first line has $z_1=0$ by comparison with $c E_{11}$, then $z_3=0$ by comparison with $e_1 w^t$. Hence it equals $d E_{22}$ by (2). The first-row corrections including zero give at most four terms by §1 with $A,A+c E_{11}$. The rank-three coefficient $A+d E_{22}$ occurs at most three times. This contradicts $m\ge9$.

In the absence of either cross position $E_{12},E_{21}$ as a correction direction, (2) leaves only a third diagonal correction, or corrections of the forms

$$
c E_{11}+s E_{13},\quad c E_{11}+s E_{31}
$$

and their counterparts with $1,c$ replaced by $2,d$, besides zero. Indeed a correction differing on both sides from both selected ones must be supported on the third diagonal entry. A correction sharing a side only with the first must have second coordinate zero on the other side and trace $c$ by comparison with the second. The two displayed types cannot both occur with $s\ne0$, since a cross pairing in (2) would be nonzero. A third diagonal correction also excludes all nonzero variations. Now positions $(1,2),(2,1)$ vanish throughout $D_0$, forcing $p$ along $e_3$. To contain the whole third row both groups must vary only in that row, and no third diagonal correction is possible. The pencil of $A+c E_{11}, A+d E_{22}$ contains $E_{33}$ by (2). Its family in §1 has $x^te_3=0$ for general $y$, so all the varying terms in both groups vanish there. At most four such terms together with at most three copies of $A$ again contradict $m\ge9$. This proves selection.

## 3. The reverse derivatives

For the pair just selected we claim $A^t x,N^t x$ are independent at the general flag of §1. First the plane $Q_y=\langle Ay,Ny\rangle$ recovers the general projective $y$.

* For the rank-two pair, intersect with each of the distinct image planes to recover $[Ay],[Ny]$. Their inverse images are two projective lines through the distinct kernels. These lines are distinct at general $y$.
* For rank-three $A$ and $\operatorname{im}N\not\subset\operatorname{im}A$, the intersection with $\operatorname{im}A$ recovers $[Ay]$.
* In the common three-space take $A=I$. The vectors $y'$ with $y',Ny'\in Q_y$ form a line unless $Q_y$ is invariant. There are only finitely many invariant planes since their normals are left eigenvectors and an eigenspace of dimension two would give a rank-one combination. A general $y$ lies in none of these planes.

If $A^t,N^t$ restricted to $Q_y^\perp$ have jointly at most one image dimension, there exists $y'$ independent of $y$ with both $Ay',Ny'\in Q_y$, violating this recovery along $y+\lambda y'$. Otherwise, if pointwise dependent, the restrictions are linearly dependent by the elementary observation of §1. Some nonzero pencil member then has image inside $Q_y$, hence equal to it by the exclusion of rank one. But the rank-two images of a pencil vary in at most one projective parameter, whereas the $Q_y$'s vary in two by recovery. The claim follows.

The differentials in $x$ are now surjective onto the three projective directions, since the two differentiated equations can be solved for the variation in $y$ for any variation in $x$. In particular the $x$'s span the full four-space and $W$ is onto. We can choose tangent directions $1,2,p$ so $b_1,b_2$ are independent modulo $y,\ b_p=0$, and $a_1,a_2,a_p$ are independent modulo $x$. Put

$$
k=\dim\mathcal K=\dim\mathcal K'=n-24\le5,
                   \qquad T=D^{-1}D_p .
$$

There is no nonzero eigenvector of $T$ in the image of $V$. For each possible nonempty support in that image preselect a representative $V(B)$ and require $y^t B\ne0$, simultaneously possible for general $y$. An eigenvector on that support would give the same eigenvalue $\mu$ for the representative since $T$ is diagonal, hence $(a_p-\mu x)y^t B=0$, impossible.

## 4. Three pairs of equations

Identify $U^*=H\oplus H$, with $H$ four-dimensional, via the two row evaluations $b_i^tB$. Set
$\Delta=\{((v,0),(0,v)):v\in H\}$. The map

$$
\begin{split}
   (\mathcal K^*)^3&\longrightarrow(U^*)^3,\\
   (\lambda_1,\lambda_2,\lambda_p)&\longmapsto
    (\lambda_2 f_1-\lambda_1 f_2,\ 
      \lambda_p f_1-\lambda_1 f_p,\ 
      \lambda_p f_2-\lambda_2 f_p)
 \end{split}
$$

has image containing $U^*\oplus\Delta$. Indeed take $\lambda_s=[g_s(C),-]$ with $C\in U'$ in (1). The three rows $a_1^t C,a_2^t C,a_p^t C$ vary independently. The first two give the whole first component and the last gives $\Delta$.

Put $R=\operatorname{im} f_p^*$, $e_0=\dim R$ and $J_0=\{v:(v,0),(0,v)\in R\}$, $j=\dim J_0$. Taking $\lambda_p=0$ shows the projection to the last two components also contains $R\oplus R$. Its intersection with $\Delta$ has dimension $j$, so

$$
2e_0-j\le3k-12\le3,\qquad 2j\le e_0 .
$$

The value $e_0=0$ would make $V(U)$ invariant under $T$, impossible by eigenvector avoidance. Thus $k=5,\ t=2,\ e_0=1$ or 2. The active formula computes on the entire first space $\langle A,N\rangle^\perp$, since the only discarded labels are the two chosen ones.

Suppose $e_0=1$. Put $F=\ker f_p,\ G=\ker g_p$, of dimensions seven and at least seven respectively. For $B\in F,\ C\in G$ the equations defining the two kernel spaces give unique $B_1,C_1$ with

$$
TV(B)=V(B_1),\quad y^t B_1=0,\qquad
  TW^t(C)=W^t(C_1),\quad x^t C_1=a_p^t C .
$$

Commuting $T$ with the diagonal of any first matrix annihilating $A,N$ yields
$C_1 B^t-C B_1^t\in\langle A,N\rangle$.
Multiplication on the right by $y$ gives zero, so the difference is zero by independence of the two anchor values.

The rows of members of $F$ span four dimensions, since otherwise $F$ lies in a two-by-three block. Multiplying the last identity by $x^t$ forces $a_p^t C=0$ throughout $G$. Thus $G$ also has columns in a plane, and its rows span four dimensions for the same reason. Take four independent rows of such $C$'s and their corresponding rows in $C_1$. The identity implies $B_1=B Z$ for a single four-by-four matrix $Z$. The two-dimensional subspace of $U$ with rows on a left eigenline of $Z$ intersects the seven-space $F$ nontrivially. This produces a forbidden eigenvector of $T$.

## 5. Varying the vertical direction

We are left with $e_0=2$. Then $j=1$ and $R=J_0\oplus J_0$, so $F=y^\perp\otimes H_0$ for the three-dimensional row hyperplane $H_0=J_0^\perp$. Move $x$ to $x+\lambda a_p$ with $y$ fixed, keeping the derivative $a_p$. Changing the derivative by a scalar multiple of the base vector only adds a scalar to the diagonal ratio. For general $\lambda$ the result just proved gives

$$
T_\lambda=(I+\lambda T)^{-1}T,\qquad
 F_\lambda=\{B\in U:T_\lambda V(B)\in V(U)\}
                =y^\perp\otimes H_\lambda .
$$

We have $V(F_\lambda)=(I+\lambda T)V(F)$ by substitution and dimension. The intersection of the $F_\lambda$ over general $\lambda$ is zero. Otherwise for nonzero $v$ in the corresponding intersection in label space, $(I+\lambda T)^{-1}v\in V(U)$ identically. Expansion at zero puts the nonzero invariant space spanned by all $T^i v$ in $V(U)$, a contradiction. Hence $\bigcap H_\lambda=0$ as well.

Define $P:F\to U$ by $TV(B)=V(PB)$. In a basis of $y^\perp$, the relation
$(I+\lambda P)F\subset y^\perp\otimes H_\lambda$
puts the off-diagonal blocks and the difference of the diagonal blocks of $P$ in every general $H_\lambda$. They vanish. Consequently a single linear map $Z:H_0\to\mathbb C^4$ satisfies

$$
T V(z w^t)=V(z(Zw)^t)\qquad(z\perp y,\ w\in H_0).
$$

Each $Z-\mu I$, with $I$ the inclusion, is injective by eigenvector avoidance. At active index $i$, take $\mu=T_{ii}$. The second read there annihilates $y^\perp\otimes\operatorname{im}(Z-\mu I)$, so its restriction to $y^\perp$ has rank at most one. Since $y$ is general, the original second coefficient has rank at most one. Indeed any two independent images would also be detected on a general two-plane. The sum of second ranks is at most $29+2\cdot3=35<48$. This proves the bound 32.

## 6. Original line supports at length forty

In any slot of a square forty-term formula, at most five coefficients have their support on a given line on either side. If five do, their other sides must span all four dimensions. In particular a line with the opposite support confined to a two-space contains at most four labels.

By cyclic symmetry and transposition write the selected first reads as $M\mapsto u_i^t M z$, with fixed $z\ne0$. For $k$ selected labels let $b$ be the rank of the other second reads on the block $z\otimes\mathbb C^4$. Setting $Mz=0$ and using the unused block to annul $b$ terms leaves the inner-three product, so

$$
40-k-b\ge32 .
$$

On the $(4-b)$-dimensional kernel in this block, only the selected terms contribute and their outputs must span $4(4-b)$ dimensions. Thus $k\ge4(4-b)\ge4(k-4)$, giving $k\le5$. At five labels the kernel is nonzero. If the $u_i$'s failed to span four dimensions, we could choose $Mz\ne0$ killed by every $u_i^t$. Multiplying by a nonzero member of the kernel would then give zero by the formula and a nonzero outer product by direct multiplication.

For completeness, a projective coefficient of rank at least two has multiplicity at most two by [the active-length argument](forty.md) §3, independently of this rectangular proof.

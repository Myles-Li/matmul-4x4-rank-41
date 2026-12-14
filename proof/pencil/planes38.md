# General planes at twelve simultaneous dimensions

Use the notation of [Radial evaluations](radial.md) with $m=38,\ n=12$ in a forty-term formula. We work over $\mathbb C$ and either orientation is allowed. At a general $Y$, let $A_b:F\to E$ be the contraction

$$
B\longmapsto b^t[B\mid B_p]\quad(b\in Y^*).
$$


We prove that $f\le e$. If $f=e\le4$, the determinant of $A_b$ is not the zero polynomial. The latter step uses the [linear family lemma](linear-family.md).

## 1. Intrinsic words and the size of a row group

For a plane $D_0\subset K$, put

$$
X_{D_0}=\{M\in L:MD_0=0\},\qquad
  C_{D_0}=\{u:D_Mu\in V(D_0\otimes R)\text{ for }M\in X_{D_0}\}.
$$

For $D_0=\ker(b|_Y)$ with $Y$ general, $X_{D_0}$ has dimension six. The map $B\mapsto D_X^{-1}V(B)$ identifies $\ker A_b$ with $C_{D_0}$ for every such plane. This follows from [Moving planes §1](planes.md) with $n=12$ in one direction. In the other direction evaluate at $X,X_p$. The two radial physical matrices of every nonzero intrinsic word have joint column space $D_0$ by [Column-preserving pairs](pure.md).

If $C_{D_0}\ne0$ for a general plane, then it is a line. The proof in [Moving planes §§1–2](planes.md) needs only two independent intrinsic words on a general plane, giving at most eighteen and at least twenty-one independent squares on their joint support. In particular $f\le e+1$.

We will count original second reads of the form $B\mapsto q(Bv)$ for fixed nonzero $v\in R^*$. There are at most six. Indeed the [rectangular appendix §5](../rectangles/rectangle-bounds.md), with the roles rotated to place these coefficients in the first slot at an inner line, gives $40-m_0\ge31+b_0$ where $m_0$ labels are chosen on that line and $4-b_0$ is the dimension of free one-row inputs. For $m_0=7$ at least two such rows are free, so at least eight products are needed among the seven. For $m_0=6$ at least one is free, so the six reads must span the whole four-dimensional space of forms on $Bv$. In particular their restrictions to $D_0\otimes R$ span two dimensions. Also, every coefficient of rank at least two has multiplicity at most two up to scaling. It belongs to an eligible pencil by taking a general auxiliary generator. The lines through the coefficient meeting the six-dimensional rank-one locus form a proper subset of the fourteen-dimensional family, and the other generator can be invertible. Apply [the active length theorem](forty.md) in this slot.

## 2. No jump on a divisor when $f=e+1$

Assume $f=e+1$. Then $e\ge3$ by [the column test](pure.md). The general intrinsic line is rational by elimination. Consider any irreducible divisor of $\operatorname{Gr}(2,K)$ whose flags meet general $Y$. At its general point $D_0$, every nonzero word in $C_{D_0}$ is faithful, meaning that $M\mapsto D_M u$ on $X_{D_0}$ is injective. Indeed, among the finitely many joint column spaces of physical inputs with a specified coordinate support constraint, the ones containing $D_0$ have to equal $K$. Planes inside a proper fixed subspace have at most two parameters. The support of $u$ supplies the two radial physical matrices, and $D_Mu=0$ would imply $M=0$ by multiplication.

On a Grassmann chart take a polynomial representative of the general intrinsic line with common factors removed. It remains nonzero at the general divisor point and still satisfies the intrinsic identity by specialization. Thus the derivative in (12) of [Moving planes](planes.md) gives all 21 squares on the six-space, using the full list of labels, since the regular representative may acquire extra support on differentiating.

If the intrinsic space at this point has dimension at least two, take $u$ supported on its whole visible set and an independent second word. Their images of $X_{D_0}$ in the eight-space $V(D_0\otimes R)$ span at least seven dimensions. Equal images would give a singular nonzero combination by an eigenvector. Use four independent common image vectors in place of three in the proof of (11) of [Moving planes](planes.md). The same skew-matrix argument gives six independent quadrics vanishing on all visible first reads, leaving at most 15 squares there.

Every invisible second read vanishes on the sum of the two images, so the restrictions of the invisible reads to $D_0\otimes R$ span at most one dimension. Each is nonzero there since subspaces inside the kernel of a fixed nonzero read have at most two parameters. Two nonproportional such reads give a pencil in which a member kills $D_0$. A rank-two member kills just one plane and a rank-one member kills a two-parameter family. Covering a divisor requires that this pencil consist of rank-one reads. They share the factor $v$, since sharing only $q$ would leave the restrictions independent. The same reasoning gives one common $v$ for all the invisible labels. If all are proportional and of higher rank there are at most two by §1. In every case at most five are invisible by §1, since six on a common line still span two dimensions on restriction. The resulting $15+5<21$ is impossible.

Therefore the maximal minors of $A_b$ have no common factor on the plane of $b$'s for general $Y$. Indeed a curve of jumps there would sweep a divisor in the Grassmannian. Each plane belongs to a one-parameter family of hyperplanes, so loci of dimension at most two meet a general such parameter plane only in dimension at most zero. The jump locus is algebraic off the finitely many planes supporting a nonzero anchor member, since it is defined by the intrinsic equations. Its generic point is not a jump. Hence the column of signed maximal minors gives a representative $u(b)$ in the active coordinates with homogeneous degree $e$ and no common factor, via the fixed injective word map.

## 3. Visibility and output defects

Write $J_*$ for the set of coordinates that are not identically zero on the intrinsic line and $z=38-|J_*|$. We work on a general parameter plane as above. Any fixed proper closed exceptional locus in the Grassmannian meets such a parameter plane in a proper subset by the flag dimension count. Write

$$
V(H_M)=D_M u,\qquad H_M\in D_0\otimes R\quad(M\in X_{D_0}).
$$

Use the six basis matrices $M_l$ of $X_{D_0}$ formed by $X,X_p$ and four lifts of $ab^t$ on $Y$, for $a$ in a basis of $O$, using a fixed linear splitting into $L$. Their degrees $\delta_l$ in $b$ are $0,0,1,1,1,1$. Consider the 21-column matrix $\Lambda$ with columns $a(M_l)\odot a(M_j)$, $l\le j$, where $\odot$ means coordinatewise multiplication of the active first-read vectors. The sum of column degrees is 28. By the intrinsic identity and its derivative,

$$
W\operatorname{diag}(u)\Lambda=0,\qquad
                         \operatorname{rank}\Lambda_{J_*}=21
$$

at the general point. In fact the derivative at the general point only uses $J_*$.

We record a restriction on the output rank for the visible set $I=\operatorname{supp}u$ at the general point or the general point of any curve in this parameter plane. At such a point $M\mapsto H_M$ is injective by the finite-support argument of §2. In the curve case, the finitely many proper support spaces intersect general $Y$ in at most a plane each, so only finitely many $D_0$ can fail this argument. Suppose $W_I$ has rank below sixteen. It includes $O\otimes R_0$ in its image, where $R_0$ is the joint row space of the $H_M$, by multiplication with all $N\in L$, since $N|_{D_0}$ is unrestricted. Consequently $\dim R_0=3$ and the $H_M$ span $D_0\otimes R_0$. Any nonzero output test annihilating this image specifies $R_0$ uniquely and has the form $c\otimes v$, with $v$ spanning its annihilator in $R^*$.

There are finitely many supports, so $R_0$ comes from a fixed finite list. Every second read outside $I$ kills $D_0\otimes R_0$. Those planes span $Y$ even along a curve and $Y$ is general. Hence those reads kill $K\otimes R_0$ and are all of the form $q(Bv)$. By §1 there are at most six. There cannot be two independent annihilating tests. Two such tests would require at least seven independent first directions to compute $c_j^t N Bv$ on $L$. Of the eight required in the full space, at most one is lost because $S$ contains a rank-three or higher member. Thus $W_I$ has rank fifteen. The single missing test $c\otimes v$ requires four active labels since $c^tL=K^*$ by absence of rank-one anchors. For each fixed row line $v$ the test $c$ is unique up to scale even across different curves, by the same seven-direction argument.

At the general point a rank loss would therefore give $|J_*|\le34$, contradicting $|J_*|\ge21+15$ by the squares. Thus $W_{J_*}$ has rank sixteen and $z\le1$.

## 4. One extra kernel column and the pole count

If $z=1$, put $\Theta=\Lambda_{J_*}$, of full column rank 21. If $z=0$, we supply one further column in the kernel of $W\operatorname{diag}(u)$ using the physical inputs.

In this latter case the $H_{M_l}$ have general joint row rank four. Otherwise, their general six-dimensional span equals $D_0\otimes R_0(b)$ for a varying three-space $R_0(b)$. Restrict to a general line of $b$'s. No rank loss of the six matrices occurs on this line by the finite-support argument. Their sixfold wedge has homogeneous coordinates of degree $6e+4$ with no common zero. On the other hand the determinant line of $D_0\otimes R_0(b)$ is $(\det D_0)^3\otimes(\det R_0(b))^2$. The plane $D_0$ has Plücker degree one and $R_0(b)$ has some integral Plücker degree $d$ on the line after removing common factors. The two maps agree at the general point, giving $6e+4=3+2d$, impossible.

Take four rows $r_j=\eta_j H_{M_{l_j}}$ forming a generically invertible matrix $P$, with fixed $\eta_j\in Y^*$. Put $d_0=\det P$, of degree $h\le4e+4$. For each index $i$, let $W_i=W\mathbf e_i$ and write

$$
d_0 u_i W_i=\sum_j z_{ij}r_j,\qquad
         [z_{i1}\ \ldots\ z_{i4}]=u_iW_i\operatorname{adj}(P).
$$

Here $z_{ij}$ has degree $h-\delta_{l_j}$. Use the same linear splitting as in §3 to choose $N_{ij}\in L$ lifting $z_{ij}\eta_j$ on $Y$. Then

$$
P_i=d_0\mathbf e_i-\sum_j a(N_{ij})\odot a(M_{l_j})
$$

has degree $h$ and lies in the required kernel, since the image of each subtracted term is $N_{ij}H_{M_{l_j}}=z_{ij}r_j$. These columns span the kernel over the function field. Indeed for a kernel vector $t$, all corrections in $\sum_i t_i P_i$ cancel by linearity in $u_i W_i$, leaving $d_0 t$. Append any one independent such column to $\Lambda$, obtaining $\Theta$.

In either case $\Theta$ is a basis matrix for the kernel of $W_{J_*}\operatorname{diag}(u|_{J_*})$. Comparing complementary maximal minors gives one nonzero homogeneous rational function $F_0$ such that

$$
\det\Theta_{J_*\setminus T}
           =\pm F_0\det W_T\prod_{i\in T}u_i\qquad (T\subset J_*,\ |T|=16).
$$

This is the usual identity for Plücker coordinates of complementary annihilators. The degree of the reduced denominator is at least

$$
16e-28-(1-z)(4e+4)\ \ge\ 12e-32\ >\ e .
$$

Every pole of order $k$ forces $\operatorname{rank}W_I<16$ at its general point. For the resulting missing test $c\otimes v$ of §3 and any $j\in J_*$ with $c^t W_j v\ne0$, adding $j$ to fifteen independent indices of $I$ completes an output basis. Thus the pole factor to power $k$ divides $u_j$. For each fixed $v$ the same $c$ works for all these factors and at least one such $j$ exists, since $W_{J_*}$ has rank sixteen.

It follows that there must be at least two different $v$'s. This already rules out $z=1$, since an identically missing second read would have to lie on both row lines. Every line used has at least four indices by §3. The plane cap of eight in the rectangular appendix forces exactly four on each, and there are at most nine lines.

## 5. The primitive cubic and the proper determinant

On any of the four-label groups write its second reads as $q_i(Bv)$ and $\rho_i=c^t W_i v\ne0$. The identity on $L$ gives

$$
c^t N=\sum_{i=1}^4\rho_i a_i(N) q_i .
$$

The $q_i$ are a basis. For the dual basis $d_i$ we have $\rho_i a_i(N)=c^t N d_i$. Also $c^t X_{D_0}=D_0^\perp$ at general planes. Indeed $c$ is not in the general span of $Ay,Ny$, where here $A,N$ denote the two anchor matrices. Otherwise their maps modulo $c$ would be pointwise dependent with at least one of rank at least two. Comparing two independent values and their sum makes the dependence constant, giving a pencil member of rank at most one. Thus one can prescribe $c^t M$ on $Y$ proportional to $b^t$ and independently adjust the remaining component by a radial matrix.

Pairing $W D_M^2 u=0$ with the missing test now gives

$$
\sum_{i=1}^4 \rho_i^{-1} u_i
                             (d_i|_{D_0^\perp})^2=0 .
$$

Write $D_0^\perp=\langle y,\tilde b\rangle$ with $\tilde b$ a lift of $b$. The four squares have a unique relation up to scaling at the general point. Its coordinates are signed three-minors, each a nonzero constant times the product of the three factors $y(d_j)\tilde b(d_k)-y(d_k)\tilde b(d_j)$ on the remaining triple. For general $y$ the six factors are pairwise nonproportional linear forms in $b$. The four cubics therefore have no common factor. By unique factorization the four $u_i$ have common divisor of degree exactly $e-3$. The pole count for this line is at most $e-3$ by §4. This contradicts $12e-32>9(e-3)$ for every $e\ge3$, proving $f\le e$.

Suppose finally $f=e=t\le4$ and $\det A_b$ is identically zero. For general $b$ the corank is one by §1. The nonzero adjugate is $g\,v(b)l(b)^t$ with primitive homogeneous polynomial vectors on the right and left, by unique factorization. Both vectors are nonconstant. The joint right kernel is zero by injectivity of $B\mapsto[B\mid B_p]$, and the joint left kernel is zero by the definition of $E$. Since the degrees sum to at most $t-1$, only $t=3,4$ remain.

At $t=4$ the left kernel vector cannot be linear. Such a vector $P b$ would make $[B\mid B_p]P$ skew for every $B\in F$, viewing the pair as a map $E^*\to Y$ and $P:Y^*\to E^*$. At rank one of $P$ this forces the products to vanish, contradicting the joint kernel condition. At rank two all skew products kill a fixed line and hence span at most a line. Three independent pairs would vanish on $\operatorname{im}P$, giving a three-space of three-by-two matrices avoiding rank one. Its projective plane meets the three-dimensional Segre in $\mathbb P^5$, a contradiction. At rank three a nonzero pair kills $\operatorname{im}P$, since the skew target has dimension three, leaving rank at most one.

In both sizes the right kernel vector is thus linear. Its coefficient map has rank three. Otherwise two independent general $b$'s could give the same nonzero word, forcing its two radial matrices to have total column span at most one. The polynomial kernel identity therefore gives a projectively linear injective family of words on all planes inside a general $Y$, with joint radial columns the corresponding plane. This is impossible by the [linear family lemma](linear-family.md), proving the asserted determinant property.

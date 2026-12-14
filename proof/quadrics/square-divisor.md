# Divisors where the supported squares are deficient

Work over $\mathbb C$ with the forty-term hypotheses, two eligible first anchors $A,N$, their annihilator $L\subset\operatorname{Hom}(K,O)$, and the 38 active labels. The anchors are maps $K^*\to O^*$, with full combined outer support, no nonzero pencil member of rank one, and a member of rank at least three. Denote the first forms by $a_i$, their diagonal on $M$ by $D_M$, the second evaluation by $V$, and the output map by $W$. Thus $WD_M V(B)=MB$ for all $M\in L,\ B\in K\otimes J$.

Let $Z\subset\operatorname{Gr}(2,K)$ be an irreducible three-dimensional family of planes with the following properties.

* The incident radial directions $[y]$ with $D\subset\ker y$ dominate $\mathbb P K^*$.
* At general $D\in Z$ there is a unique projective word $\lambda$ with

$$
D_M\lambda=V H_D(M),\qquad H_D(M)\in D\otimes J
                     \quad(M\in X_D=\{M\in L:MD=0\}),
$$

  and the physical lift $H_D$ is injective. These are the ordinary conclusions of [the two-tangent argument](../planes/two-tangents.md), §4, when the nonzero multiplier is given.

Write $I=\operatorname{supp}\lambda$ at the general point. Suppose

$$
\operatorname{span}\{(a_i|_{X_D})^2:i\in I\}
                              \ne\operatorname{Sym}^2 X_D^* .
$$

We will obtain a fixed plane $K_0\subset K$ with $Z=\{D:D\cap K_0\ne0\}$, or the family of planes for which $\mathbb P(D^\perp)$ meets a fixed smooth plane conic of special normals. The second case requires a singular anchor pencil and a rank-three relation.

## 1. A tensor product with the conormal

Take a nonzero $Q'\in\operatorname{Sym}^2 X_D$ annihilating the supported squares. We regard the relation space at the general point, and may choose a relation of a specified available rank on a dominating irreducible family. Write $\iota:X_D\hookrightarrow O\otimes D^\perp$ for inclusion and $\nu\in D^\perp\otimes D$ for a nonzero conormal to $Z$ at $D$. Then in the indicated order of tensor factors,

$$
(\iota\otimes H_D)Q'=\Gamma\otimes\nu,\qquad
                                    \Gamma\in O\otimes J .          \tag{1}
$$

Indeed the word has a rational choice of representative near a general point, by uniqueness and linear algebra. For a tangent $T:D\to K/D$ to $Z$ lift $M\in X_D$ along the moving plane. Its derivative satisfies $\dot M|_D=-\bar M T$, with $\bar M:K/D\to O$. Differentiation of $WD_M^2\lambda=0$ and the mixed product identity give

$$
W D_M^2\dot\lambda=2\bar M T H_D(M).
$$

The left side pairs to zero with $Q'$, since the support of $\dot\lambda$ lies in $I$. Thus all the scalar components on the right annihilate the tangent hyperplane, proving (1).

By injectivity of both maps and symmetry of $Q'$, equation (1) gives

$$
\begin{split}
      \iota(\operatorname{im} Q')&=\operatorname{col}\Gamma
                                       \otimes U_\nu,\\
        H_D(\operatorname{im} Q')&=D_\nu\otimes\operatorname{row}\Gamma,\\
                 \operatorname{rank}Q'&=\operatorname{rank}\Gamma
                                              \operatorname{rank}\nu ,
 \end{split}
$$

where $U_\nu\subset D^\perp,\ D_\nu\subset D$ are the two supports of $\nu$. In particular $\Gamma\ne0$. No relation has rank one, since the first forms on $I$ separate $X_D$ by $D_M\lambda=V H_D(M)$.

A rank-two relation can be written $Q'=M_1\odot M_2$ with independent $M_1,M_2\in X_D$, using the factorization of a binary quadratic. Its support condition says $a_i(M_1)a_i(M_2)=0$ on $I$. Thus the first reads of $M_1$ and the second reads of $H_D(M_2)$ have disjoint supports on the active table, as do the other two in reverse order. We may fix all four supports on an irreducible dominating family, since there are finitely many choices. Hence for independent general choices on this same family the actual product gives

$$
M_1(D)H_{D'}(M_2(D'))=M_2(D)H_{D'}(M_1(D'))=0 .          \tag{2}
$$

The notation allows all finite choices needed to order the two factors, and any additional parameters of a relation.

## 2. The conormal has rank one

Suppose $\nu$ has rank two. If $\operatorname{rank}\Gamma\ge2$, then $\iota(X_D)$ contains $U\otimes D^\perp$ for some two-space $U\subset O$. This implies

$$
A D^\perp + N D^\perp\subset U^\perp.
$$

For general $[y]\in\mathbb P(D^\perp)$ in the incidence over $Z$, the two vectors $Ay,Ny$ are independent. The displayed space must therefore be their span. Now hold general $y$ fixed. The incidence has dimension four and dominates a three-space, so the distinct $D^\perp$'s through $y$ together span at least three dimensions. Assume $A$ has rank at least three, by changing the anchor basis. The inverse image of $\langle Ay,Ny\rangle$ under $A$ has dimension at least three. This rules out rank four. At rank three it forces $Ny\in\operatorname{im} A$ for general $y$, contrary to full combined support.

We are left with rank one for $\Gamma$, and rank two for $Q'$. By (1) the two factors of $Q'$ and their images have the form

$$
M_1=x y_1,\quad M_2=x y_2,\qquad
   H_D(M_1)=t_1\otimes u,\quad H_D(M_2)=t_2\otimes u,
$$

where $y_1,y_2$ span $D^\perp$ and $t_1,t_2$ span $D$. Write $T_i\subset K$ for the span of all the corresponding $t_i$'s on the chosen family and $d_i=\dim T_i$. The three-dimensional range of $D$ gives $d_1+d_2-2\ge3$. But (2) gives $y_1\in T_2^\perp,\ y_2\in T_1^\perp$. The three-dimensional range of $D^\perp$ therefore gives $6-d_1-d_2\ge3$, a contradiction. This proves that the conormal has rank one.

## 3. Classification of the special normals

Write $\nu=y\otimes t$. Whenever a rank-two relation occurs at the general point, (1) gives

$$
M_i=x_i y,\qquad H_D(M_i)=t\otimes u_i\quad(i=1,2).
$$

Let $T_0$ and $U_0$ be the spans of the $t$'s and $y$'s respectively over the family. Equation (2) says $U_0\subset T_0^\perp$. Each span has dimension at least two, since planes through a fixed line and planes inside a fixed hyperplane each form a family of dimension two. Thus both spans have dimension two. Putting $K_0=T_0$, we obtain

$$
Z=\{D:D\cap K_0\ne0\}.                  \tag{3}
$$

Here and below equality is for closures. The right side is irreducible of dimension three by first choosing a line in $K_0$ and then a plane through it.

If there is a rank-three or higher relation, (1) puts the whole image of that relation in

$$
P_y=\{xy\in L:x\in O\},
$$

so $Ay,Ny$ are dependent. Their simultaneous zero locus has projective dimension at most zero because one anchor has rank at least three. Since $y$ cannot be constant, the general rank is exactly three for the relation and $\dim P_y=3$. If there is no rank-two relation, the space of relations is one-dimensional. Indeed every relation is supported on $P_y$ by (1), and the determinant on a pencil of ternary quadratics has a projective zero.

The dependent directions lie in the union of projective kernels of the anchor pencil. There are finitely many members of rank two, since at least one three-minor is not identically zero. Each of those members contributes a line. If the generic member is invertible, only finitely many other directions are available. If the generic member has rank three, the kernel directions of those members trace at most a curve. Thus $y$ varies along one irreducible curve. A line of directions again gives (3), taking $K_0$ to be its annihilator.

To describe the remaining case, suppose the pencil is singular and the curve is nonlinear. In the homogeneous polynomial ring of the pencil parameter the adjugate has rank one and degree three. Factor it into a scalar times a primitive column times a primitive row. Such a factorization follows by dividing a nonzero column by the gcd of its entries, applying proportionality over the fraction field to the other columns, and using primitivity to obtain polynomial multipliers. All factors may be taken homogeneous. The column gives the moving kernel, so has degree at least two here. The row has degree at least one since a fixed left kernel would contradict full combined support. Consequently their degrees are two and one, and the scalar is constant. A nonlinear image given by binary quadratics is a smooth plane conic $\mathcal C$.

In this case $Z$ is the family of planes with $\mathbb P(D^\perp)$ meeting $\mathcal C$. Indeed that family is irreducible of dimension three by marking the point of the conic and then choosing the plane in its kernel. This description also applies to (3) with $\mathcal C=\mathbb P K_0^\perp$. The general plane in either family has a unique marked point $[y]$. A general projective line through that point in the dual three-space meets the given curve only there. Write $y'$ for a derivative in a local lift of the curve and put $Y=\ker y$, $K_0(y)=\ker y\cap\ker y'$. For general $D\subset Y$ the line of $t$ is $D\cap K_0(y)$. Indeed the equation $yD=0$, differentiated through this incidence and tested at $t\in D\cap K_0(y)$, gives $y(Tt)=0$. This identifies the conormal, since the incidence is generically one-to-one in characteristic zero.

For a general fixed $k$, the normals through $k$ are the intersections of $\mathcal C$ with $\mathbb P k^\perp$. For each such normal the planes containing $k$ are $\langle k,t\rangle$ with $[t]\in\mathbb P K_0(y)$. In the rank-two case one can keep the factors $M_i$ fixed for general $D\subset Y$ at this $y$. A relation in $\operatorname{Sym}^2 P_y$ at one general plane is a relation at every other general plane in $Y$ with the same support, since $P_y$ lies in all their $X_D$'s. The same observation applies to the rank-three relation and its entire image.

# Two injective multipliers on a moving plane

We work over $\mathbb C$. Keep the active formula

$$
W D_M V(B)=M B\qquad(M\in L)
$$

on $L=S^\perp\subset\operatorname{Hom}(K,O)$, with $S=\langle A,N\rangle$ an eligible pencil as in [the radial setup](../pencil/radial.md). All spaces $K,O,J$ have dimension four. For a plane $D\subset K$ put

$$
X_D=\{M\in L:M D=0\}.
$$

At a general member of an irreducible family of planes of dimension at least two, suppose

$$
\dim X_D=6,\qquad
    (Ay,Ny)\ne(0,0)\quad\text{for every }0\ne y\in D^\perp.         \tag{1}
$$

A word $u$ is called a physical multiplier on $X_D$ here if

$$
D_Mu=V(H^u(M)),\qquad
                     H^u:X_D\longrightarrow D\otimes J .
$$

Since $V$ is injective, the lift $H^u$ is unique. We show that at such a general $D$ there cannot be two multipliers $u_0,u_1$ for which every nonzero combination of $H^{u_0},H^{u_1}$ is injective.

## 1. A restriction on squares

We use the linear algebra result of [Two physical multipliers §2](../pencil/intrinsic.md), which is independent of the family used there. Let $H_0,H_1:X\to\mathbb C^8$ be a pencil on a six-space, injective for every nonzero coefficient pair. Suppose a set of linear forms $\lambda_i\in X^*$ satisfies

$$
\eta_i H_0=s_i\lambda_i,\qquad
   \eta_i H_1=t_i\lambda_i,\qquad (s_i,t_i)\ne(0,0)
$$

for some $\eta_i\in(\mathbb C^8)^*$. Then the span of the $\lambda_i^2$ cannot contain all products of forms from two subspaces of $X^*$ each of dimension at least three.

For our application choose the two multipliers locally as rational sections near a general smooth $D$, preserving injectivity of the pencil. Indeed they are obtained from linear equations of locally constant rank. Noninjectivity for some projective pencil parameter is closed by projectivity, so suitable constant coordinates in local frames suffice. Write $X=X_D$, $H_j=H^{u_j}$ for $j=0,1$, and take the index set of the union of the two supports, constant on a dense open set. In the preceding result use $\lambda_i=a_i|_X$, $\eta_i=V_i|_{D\otimes J}$ and $(s_i,t_i)=((u_0)_i,(u_1)_i)$.

## 2. Differentiating along the plane family

The tangent space of this family in $\operatorname{Hom}(D,K/D)$ contains a nonzero rank-one map $p\otimes h$. On any pencil of two independent directions the binary determinant vanishes at some projective point. Extend $M\in X_D$ to a local section of the moving six-space. In the chosen direction

$$
\dot M|_D=-(\bar M p)h ,
$$

where $\bar M:K/D\to O$ is the induced map. Since $M H_j(M)=0$, differentiating $W D_M^2 u_j=0$ gives

$$
W D_M^2\dot u_j=
                          2(\bar M p)\otimes h H_j(M).
$$

Here the term $W D_{\dot M}D_Mu_j=\dot M H_j(M)$ uses only $\dot M\in L$. Each left side uses squares in the specified support.

## 3. Contradiction

The coordinates of $\bar M p$ span at least three forms on $X$. Indeed the kernel consists of $M=x y^t$ for a fixed line of $y$'s in $D^\perp$ killing $p$. Condition (1) puts at least one independent constraint on $x$, so this kernel has dimension at most three. The coordinates of $hH_0(M)$ and $hH_1(M)$ together span at least three forms as well. Otherwise on a common four-space both $H_j$ take values in the four-dimensional $(\ker h)\otimes J$. The determinant of that square pencil vanishes somewhere on the projective line, impossible. We now have all the products prohibited in §1, proving the assertion.

## 4. Planes through general inner lines

Suppose the family covers general lines $\langle k\rangle\subset K$. Then (1) holds at general $D$ in the family. The anchors have at most a common kernel line because some member has rank at least three, and a general $k$ cannot be annihilated by such a fixed nonzero covector. Any loss of a pencil equation on the full eight-space killing $D$ would make $D$ the entire inner support of a rank-two member. There are only finitely many such members since a three-minor is not identically zero.

Assume now the local paired input condition of the five-row calculation. Call $y$ good when the radial diagonals at a general basis of $P_y=\langle Ay,Ny\rangle^\perp$ are invertible and their input pairs contain no nonzero pair whose total column span has dimension one. This holds on a dense open set by [Column-preserving input pairs](../pencil/pure.md) at simultaneous dimension twelve. Whenever a good $y$ annihilates $D$, a nonzero multiplier has total lift columns spanning $D$, as can be seen by evaluating at these two radial matrices.

For any possible support $I$ of a multiplier let $T_I$ be the total column span of all second inputs with active reads supported on $I$. If $H^u$ has a nonzero kernel, such a kernel element kills $T_I$ by ordinary multiplication. Thus $D\subset T_I\subsetneq K$ when the lift columns span $D$, impossible at a general member of a family covering general lines, by finiteness of the list of $T_I$. Hence whenever such general planes admit a good $y$, all nonzero physical multipliers have injective lifts there. Sections 1–3 then bound their space by one dimension.

For clarity, the only possible exception over a general line $\langle k\rangle$ comes from a finite list of fixed points $[z]$, at $D=\langle k,z\rangle$. Indeed if no good $y$ annihilates $D$, the projective line $\mathbb P(D^\perp)$ lies in a fixed proper closed subset of $\mathbb P K^*$, the complement of a dense open of good points. Any irreducible family of such planes covering general $[k]$ has dimension at least two, by counting the points on each line $\mathbb P D$. Its dual lines must sweep out a surface. Through a general smooth point of this surface there is a positive-dimensional family of the lines, all lying in its tangent plane. Their union is dense in that plane. Thus the surface is a plane component of the closed subset, giving the condition $z\in D$ for a fixed $[z]$. There are only finitely many components of the locus of lines in the closed subset, and those not covering general $[k]$ in the primal space can be avoided.

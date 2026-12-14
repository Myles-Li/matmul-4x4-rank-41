# The twelve pure tensors of the two-component system

Assume the six-dimensional case of [the reduction](two-projections.md), and identify $\mathcal S$ with its image in $K\otimes G$. The scheme of pure tensors is

$$
Z=\{([z],[\gamma])\in\mathbf P K\times\mathbf P G:
                 z\otimes\gamma\in\mathcal S,\quad
                 z^2\otimes\gamma\in\mathcal T\}.
$$

The following assertions concern this hypothetical system over the complex numbers.

* $Z$ is finite of length twelve. Its local rings have length at most three and are curvilinear.
* The image in $\mathbf P K$ remembers the full scheme locally. In particular the bound on multiplicities applies in the inner space itself.
* At a fixed $[\gamma]$ the dimension of $K_\gamma=\{z:z\otimes\gamma\in\mathcal S\}$ is two or three. In dimension three the fiber is a complete intersection of two conics in a plane, of length four.

Let $A_1,A_2\in K^*\otimes G^*$ be a basis of the two defining equations of $\mathcal S$. The symmetric tensors $T\in\operatorname{Sym}^2K\otimes G$ whose contractions all belong to $\mathcal S$ form a twelve-space. Indeed the eight scalar constraints are independent. A dependence is a linear syzygy $a A_1+b A_2=0$ with $a,b\in K^*$. As in [the vertical fiber argument](vertical-fiber.md), it would force a common $G^*$ factor, excluded by §3 of the reduction. There are thus two further independent linear equations defining $\mathcal T$ in this twelve-space. Consequently $Z$ is defined by two equations of bidegree $(1,1)$ and two of bidegree $(2,1)$.

The projection to $\mathbf P K$ cannot have positive-dimensional image. Otherwise it meets a general $\mathbf P(\ker y)$, giving a rank-one tensor in the local space $U_y$, which is impossible. Every fiber of this projection has at most one point by the vertical fiber argument, since the equations are linear in $\gamma$. Near every point one coefficient of a linear equation in $\gamma$ is invertible, so $\gamma$ can even be eliminated locally. Thus $Z$ is finite. Four equations on the smooth fourfold give a complete intersection. Its degree is the coefficient of $H^3t$ in

$$
(H+t)^2(2H+t)^2=12H^3t
          \qquad(H^4=t^2=0),
$$

where $H,t$ are the hyperplane classes of the two factors.

At each point the local algebra $A$ is Artin Gorenstein by the complete intersection property. Normalize representatives $v,\gamma$ on affine charts there. The components of $v$ generate $A$, since $\gamma$ was eliminated. The word $u=\pi(v^2\otimes\gamma)$ has a unit coordinate, since a nonzero pure tensor has nonzero word by the simultaneous identity. On the kernel of $M\mapsto Mv$, the same identity gives $D_Mu=V(v\otimes R_{v\gamma}(M))$. The [local row lemma](socle-rows.md) now gives the length bound and curvilinearity at every point.

Finally $K_\gamma$ is defined by two linear equations and is never all of $K$ by §3 of the reduction. Dimension three leaves exactly two conics on $\mathbf P K_\gamma$, with no common component by finiteness. This proves the assertions.

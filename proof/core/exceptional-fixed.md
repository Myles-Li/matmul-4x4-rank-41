# Fixed directions above an exceptional hyperplane

Retain the notation of [the exceptional-line lemma](exceptional-line.md) and the saturated bundle $U$ of [the point-plane calculation](../planes/point-plane.md). Define the **fixed** space

$$
P(z)=\{u\in\mathbb C^{38}: D_Mu\in\operatorname{im}V\text{ for every }M\in L_z\}.
$$

For general $y$ on the plane $y(z)=0$, the intersection $P(z)\cap U_y$ is constant on that plane.

In fact $U_y$ denotes the unique regular continuation as a map to the Grassmannian on the open set of definition. This contains the general point of every divisor by primitive Plücker coordinates. The two anchor values are independent on the same open set after further shrinking. In a tangent direction $\dot y$ with $\dot y(z)=0$, take any local section $u(y)$ of the intersection on the plane of constant rank. The derivative belongs to $P(z)$ since the latter is a fixed linear space. Choose a general $b_0\in K^*$. On a neighborhood of the point under consideration, $A_{b_0}:U\to\mathscr E$ is an isomorphism in local trivializations. This follows by choosing an ordinary general base line through a general point of the specified plane, as in the point-plane calculation. Indeed a general line in the ambient projective three-space meets that plane at a general point. Hence

$$
(dU)_y(b)=(dU)_y(b_0)\,A_{b_0}^{-1} A_b
$$

extends to this neighborhood from its dense open subset by the following radial differential identity. At ordinary $y$, differentiate $D_{x(y)y}u(y)\in\operatorname{im}V$ along $b$, extending any $x\in P_y$ to a local section. The matrix $\dot x y+x b$ belongs to $L$ and restricts on $\ker y$ to $x b$. Thus

$$
[D_{xy}\dot u]=-(A_b u)(x)
$$

by [radial evaluation](../planes/radial-kernel.md). The same right side is obtained by taking the tangent $b_0$ and the initial vector $A_{b_0}^{-1}A_bu$. The difference of the two derivatives lies in $U_y$ by its definition, which proves the claimed identity. The vanishing of $A_{\dot y}u$ follows because a lift $M$ with $M|_{\ker y}=a\dot y|_{\ker y}$ always kills $z$. Thus the derivative also belongs to $U_y$, and the Grassmannian differential of $P(z)\cap U_y$ on the plane is zero. The intersection is constant in characteristic zero. Denote it by $H_z$.

This argument does not require $U_y$ to equal the solution space of the unsaturated radial equations at the exceptional point. In particular, with $D=\langle k,z\rangle$ for general $k$, any limiting multiplier in $P(z)$ belonging to a saturated $U_y$ for a general incident pair belongs to the same fixed $H_z$.

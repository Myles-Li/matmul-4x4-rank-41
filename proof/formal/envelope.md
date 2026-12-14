# Nine dimensions for the physical matrices

Continue with the [cyclic space](section.md) $X$ and write $T_x=\pi x$, $\rho(x)=T_x y$. Thus $\rho(C_a x)=T_x a$. We will bound the span of certain physical inputs in $K\otimes J$. The order in which the space and the radial direction are selected is part of the argument.

## Linear terms

The commuting operators $C_a$ generate a unital commutative algebra of operators on $X$. Evaluation at $z$ maps this algebra onto $X$ by cyclicity. An operator in the algebra killing $z$ kills every translate of $z$, so evaluation is an isomorphism. Write $x u$ for the product transferred to $X$. Its unit is $z$, and $C_a(xu)=(C_a x)u=x(C_a u)$.

We have the exact equality


$$
\ker\rho=\{C_a z:a\in K^*\}.
$$


Inclusion follows from $T_z=0$. The left side has dimension three, since $\rho$ maps onto $S_0$. For the other inequality, take $x$ with $0\ne T_x\in N$. The map $v\mapsto\rho(xv)$ sends $C_a z$ to $T_x a$, hence has rank two on the right side. It kills $z=C_y z\ne0$ there. This proves the equality. See `NineProduct` and `NineLinear`.

## The response to a linear family

For $T\in Y$ and $M\in L$ write $B_M(T)\in K\otimes J$ for the matrix with $aB_M(T)=R_{Ta}(M)$ for $a\in K^*$. A compatible word $w(T)$ satisfies


$$
D_M w(T)=V(B_M(T))+\sum_i F(M e_i,T e^i),
$$


where $e_i,e^i$ are dual bases of $K,K^*$. We use active coordinates throughout. Choose the carried word linearly in $x$ for $T=T_x$ by splitting the projection of the linear space of admissible pairs. Denote this word by $w_x$.

Consider a family $f:X^*\to L$. The elementary families $x\otimes M$, sending a functional $\lambda$ to $\lambda(x)M$, span this space. Define two linear maps $G,P$ on families by


$$
G(x\otimes M)=\sum_i C_{e^i}x\otimes M e_i,\qquad
 P(x\otimes M)(u)=R_{\rho(ux)}(M).
$$


Here $G(f)$ is a map $X^*\to O$, and $P(f)$ is a map $X\to J$. Define $\mathcal B_u(f)$ by $a\mathcal B_u(f)=P(f)(C_a u)$. For an elementary family this is $B_M(T_{ux})$.

For each active label $j$ use the channel $u\mapsto[x\mapsto (w_{ux})_j]$ from $X$ to $X^*$. This map intertwines $C$ with its dual. The response also intertwines the two actions, since $C_a$ can be applied to either factor of $ux$. The carried-word identity on elementary families gives


$$
a_j(f(\text{channel}_j(u)))=V_j(\mathcal B_u(f))
                  +\mathcal R_u(G(f))_j,
 \qquad \mathcal R_u(v\otimes b)=F(b,\rho(uv)).
$$


Indeed the sum in the word identity is obtained by applying $\mathcal R_u$ to the displayed expression for $G$. Both sides are linear in $f$. The last term disappears on $\ker G$. The first slot evaluates onto $O$ at every nonzero inner vector by absence of rank-one members of its annihilator. Thus the [row bound](rows.md) applies and gives


$$
\dim P(\ker G)\le\dim X=7.
$$


This is the use of `Cyclic.Equations.upper` in `NineLinear`. The identities preceding it are in `NineExpansion` through `NineFormula`.

## The two extra dimensions

For any first matrix $M$, define $g(M)=\sum_i C_{e^i}z\otimes M e_i$. Let $U$ be the inverse image under $G$ of $g(\operatorname{Hom}(K,O))$. On the subspace $z\otimes L$ the readout $\mathcal B_z$ is zero and $G$ has image $g(L)$. Thus


$$
\begin{aligned}
 \dim\mathcal B_z(U)
 &\le \dim \mathcal B_z(\ker G)+\dim G(U)-\dim g(L)\\
 &\le 7+\operatorname{codim} L=9.
 \end{aligned}
$$


The first inequality follows by factoring the readout modulo $\mathcal B_z(\ker G)$ through $G(U)$. This argument allows $g$ to have a kernel.

For $M\in L$ suppose $T_x(aM)=0$ for all $a\in O^*$. Then $C_{aM}x\in\ker\rho$. Choose a matrix $M'$ with $C_{aM}x=C_{aM'}z$ by solving for each basis row separately. This says $G(x\otimes M)=g(M')$, so the space above contains $B_M(T_x)$. Each such matrix has columns in $H$ since $T_x q=0$. Intersecting with $H\otimes J$ retains all of them. The dimension and inclusion are proved in `NineConstants` and `NineCeiling`.

## Choosing the space before taking a general section

So far the auxiliary spaces could depend on $y$. We need a fixed space of dimension at most nine on which evaluation at $y$ has maximal rank. Here is how to avoid a circular choice.

Fix the formula and the two first labels. The common normal $q$ is chosen solely from those data. Consider all spaces $W_*\subset H\otimes J$ of dimension at most nine admitting a six-space $Y_*$ of compatible tensors killing $q$ with the following properties.

* Evaluation of $Y_*$ at every covector has rank at most four.
* The space $W_*$ contains every $B_M(T)$ for $T\in Y_*$, $M\in L$ and $T(aM)=0$ for all $a\in O^*$.

Choose one such space when possible, with an arbitrary default otherwise. Neither condition mentions the variable radial covector. The construction just proved ensures that a choice exists whenever the branch occurs. Indeed $Y$ has all its values in $S_0$ of dimension four.

For the current $y$, the kernel on the chosen $Y_*$ has dimension at least two. Any compatible tensor vanishing at $y$ is a tensor of a local pair by the exact radial kernel calculation. Since it kills $q$, it belongs to $N$. Consequently that kernel is exactly $N$. Thus the fixed $W_*$ suffices for all the local tensors used below, even if the larger spaces $Y_*,Y$ differ.

There are only finitely many choices of the two labels. We may therefore arrange simultaneously for every chosen $W_*$ that the dimension of $\{yB:B\in W_*\}$ is maximal. If this dimension is $k$, three covectors restricting to a basis of $H^*$ recover a matrix in $W_*$ and give $\dim W_*\le3k$. The [plane](comparison.md) $D=H\cap\ker y$ consequently satisfies


$$
\dim(W_*\cap(D\otimes J))=\dim W_*-k\le\tfrac23\dim W_*\le6.
$$


See `NineEnvelope`, `NineGeneral`, `HorizontalFiber` and `NinePanel`.

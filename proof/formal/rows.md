# The row bound for commuting operators

This is the linear result used in the formal exclusions. It provides an alternative to the finite-algebra calculation in the [local row chapter](../core/socle-rows.md). The proof below includes the passage from a cyclic space to two arbitrary finite-dimensional spaces.

## The equations

The fourteen-dimensional first slot $L$ evaluates onto $O$ at each $0\ne v\in K$. Every inactive first form vanishes on $L$. We use the [physical row inequality](../pencil/rows.md) in the following form. If $M$ runs through a subspace $M_0$ of first matrices and all products of reads at $(M,v\otimes j)$ vanish label by label for all $j\in J_0$, then


$$
v\ne0,\quad\dim J_0\ge2\quad\Longrightarrow\quad
 \dim M_0+\dim J_0<10.
$$


The formal proof of this input is `Restriction.physical_rows`.

Let $D,U$ carry commuting tuples $P_a,Q_a$, linear in $a\in K^*$, each with value the identity at the same $y$. Use dual bases $e_i,e^i$ in $K,K^*$ and write $P_i=P_{e^i}$, $Q_i=Q_{e^i}$. For $f:D\to L$ put


$$
G(f)(x)=\sum_i f(P_i x)e_i.
$$


Suppose a linear response $f\mapsto R(f):U\to J$ and channels $C_j:U\to D$ satisfy $C_j Q_i=P_i C_j$ and $R(f)Q_i=R(fP_i)$. For each active label $j$ require


$$
a_j(f(C_j x))=V_j\left(\sum_i e_i\otimes R(f)(Q_i x)\right)
 \qquad(x\in U,\ G(f)=0).
$$


**Row bound.** There exists $l\in J^*$ such that $h\mapsto l h$ is injective on $R(\ker G)$. In particular $\dim R(\ker G)\le\dim U$.

We first record an extension property. A solution of $G(f)=0$ on an invariant subspace extends to the whole input space. Enlarge the subspace one dimension at a time using a joint eigenvector modulo the present subspace. If $P_i x=v_i x+x_i$ with $x_i$ in the present subspace, the new equation is $f(x)v=-\sum_i f(x_i)e_i$. The normalization gives $y(v)=1$, so a choice exists by the hypothesis on $L$. In particular at any nonzero joint eigenvector of weight $v$, the possible values of $f$ fill $L_v=\{M\in L:Mv=0\}$, of dimension ten.

## The cyclic case

First take $U=X$ cyclic with generator $z$, $D=X^*$, $P_i=Q_i^*$. Write $\mathcal H=R(\ker G)$. It is invariant under right composition by all $Q_i$. A row $h$ of weight $v$ satisfies $hQ_i=v_i h$. It is determined by $h(z)$, since $z$ generates. The joint eigenspace of weight $v$ in $X^*$ has dimension at most one for the same reason. If there is a nonzero row of that weight, choose the dual eigenvector $\eta$ with $\eta(z)=1$. Then $h(x)=\eta(x)h(z)$ for every such row.

For fixed $v$ let $r$ be the dimension of the weight space of rows. Define


$$
M_0=\{f(\eta):G(f)=0,\ R(f)=0\},\qquad
 E=\{R(f):G(f)=0,\ f(\eta)=0\}.
$$


Applying rank-nullity to the joint image of evaluation at $\eta$ and response gives


$$
\dim\mathcal H+\dim M_0=10+\dim E. \tag{1}
$$


Every $C_j$ is symmetric as a bilinear form on $X$. Indeed the intertwining relation moves any polynomial in the operators from one variable to the other, and both variables are polynomial translates of $z$. If $V_j(v\otimes h(z))\ne0$ at an active label, its equation for a solution giving $h$ shows that a nonzero multiple of $\eta$ is in the image of $C_j$. Here symmetry turns the functional $x\mapsto a_j(f(C_j x))$ into a value of $C_j$. Applying the equation to solutions with response zero now shows that $a_j(M)=0$ for every $M\in M_0$. Thus the physical row inequality gives


$$
\dim M_0+r\ge10\quad\Longrightarrow\quad r\le1. \tag{2}
$$


In particular a system supported entirely on eigenrows of one weight has image of dimension at most one. Moreover two such systems on the same $X$ at the same weight give at most one dimension **together**. If both are nonzero, their two spaces $M_0\subset L_v$ have dimension at least nine by (1). Their intersection has dimension at least eight and annihilates both sets of rows label by label. Two independent output rows would violate the physical row inequality. See `CyclicCount`, `CyclicDetector` and `CyclicUnion`.

## Excluding first differences

Put $N_i=Q_i-v_i$. Replacing $R(f)$ by $R(f)N_i$ and $C_j$ by $C_jN_i$ gives another system. Each difference $hN_i$ belongs to $E$, since $P_i\eta=v_i\eta$. Suppose all differences are eigenrows of weight $v$ and some difference is nonzero. The preceding comparison of systems shows that every difference lies on one line $\mathbb Ch_0$. Thus


$$
hN_i=d_i(h)h_0,\qquad d:\mathcal H\to K.
$$


Write $d_0=\dim d(\mathcal H)>0$. We have $\dim\mathcal H=r+d_0$, $r\le4$, and $y(d(h))=0$.

Choose $l_0$ with $l_0 h_0(z)=1$, so $\eta=l_0 h_0$. At any active label detecting $v\otimes h_0(z)$, put $\beta=V_j(v\otimes h_0(z))\ne0$. For $h=R(f)$ with $G(f)=0$, write $\mu(x)=a_j(f(C_jx))$. The equation for $N_i x$ gives


$$
\mu N_i=\beta d_i(h)\eta,\qquad (l_0 h)N_i=d_i(h)\eta.
$$


Therefore $\mu-\beta l_0 h$ lies on the dual eigenline. Both $\mu$ and $\eta$ lie in the image of $C_j$, so $l_0 h$ also belongs to that image.

Take $g$ with $G(g)=R(g)=0$. It follows that $g(l_0h)$ has zero first read at every active detector of $v\otimes h_0(z)$. By correctness $g(l_0h)v=0$. Evaluating $G(g)=0$ at $l_0h$ then gives $g(\eta)d(h)=0$. Every matrix of $M_0$ kills both $v$ and $d(\mathcal H)$. Since $y(v)=1$,


$$
\dim M_0\le12-4d_0,\qquad
 11\le r+d_0+\dim M_0.
$$


The second inequality uses $\dim E\ge1$ in (1). Hence $3d_0\le r+1\le5$, so $d_0=1$. Now (2) gives $r\le1$, contradicting $3d_0\le r+1$. This proves the first-difference assertion. Lean first compares the images of individual differences in `CyclicFirst` and `CyclicPure` and then uses the dimension argument in `CyclicNoTangent`.

For a system with only one weight, induction on the image dimension makes every difference an eigenrow. Indeed each difference image is a proper invariant subspace since the corresponding operator has nonzero kernel there on the original image. The result just proved then shows all differences vanish.

For an arbitrary family of systems on this same cyclic space, consider the sum of their images. Its eigenspace at each weight has dimension at most one. To see this, remove any other weight $w$ by shifting the entire family by $Q_i-w_i$ for a coordinate with $v_i\ne w_i$, repeating as needed. This preserves the eigenspace at $v$ and strictly decreases total dimension while weight $w$ remains. In the single-weight case each system is pure by the preceding argument and their images together give at most one dimension. Only finitely many joint weights are possible. Choose a scalar projection $l$ nonzero on the values at $z$ of these finitely many eigenlines. Its kernel on the total image is invariant and has no eigenvector, hence is zero.

## Arbitrary input and output spaces

Let $X$ be the unital algebra generated by the paired operators $(P_i,Q_i)$ on $D\oplus U$, acting on itself with cyclic generator $1$. Each $u\in U$ gives an intertwiner $s_u:X\to U,\ T\mapsto T u$. A basis of $D^*$ gives intertwiners $j_k:D\to X^*$ by $j_k(d)(T)=l_k(Td)$. Together these embed $D$ into a direct sum of copies of $X^*$, since evaluation at $1$ recovers every basis coordinate.

Extend any solution from this embedded subspace and split the extension by summands. We get $f=\sum_k f_k j_k$ with every $f_k$ a solution on $X^*$. For each $k,u$, the assignments $h\mapsto R(h j_k)s_u$ and $j_k C_i s_u$ satisfy the cyclic equations. Apply the single scalar projection just obtained for the family of all these systems. If $lR(f)=0$, then $R(f)s_u$ belongs to the total image and has zero scalar projection. Thus it vanishes. Evaluating at $1$ for every $u$ proves $R(f)=0$. The formal transfer is in `OrbitExtension` through `OrbitBound`.

# Eliminating the nonzero row by product tests

Work over the complex numbers with [the simultaneous system](universal-system.md) and [the five-dimensional alternative](two-projections.md). We use the 38 active labels on $L=S^\perp$, where $S=\langle A,N\rangle\subset O^*\otimes K$ is the original pencil. It has no rank-one member, has general rank at least three and has combined image $O^*$ as a pencil on $K^*$. Each active first form $a_i$ is nonzero on $L$ and each $W_i\in O\otimes J$ is nonzero. Recall the formulas

$$
W D_M V(B)=MB,\qquad W D_M F(a,s)=a\otimes R_s(M)+\psi(Mp(s),a)
 \quad(M\in L).
$$

We can use any gauge in [the hyperplane calculation](../planes/hyperplane-correction.md). In particular $p(\mathscr E_y)\subset\ker y$ for general $y\in K^*$, with $\dim\mathscr E_y=4$.

**Proposition.** In the five-dimensional alternative no pure point has a nonzero row on $L_z$.

## 1. First forms on a moving hyperplane

Consider an irreducible family of nonzero product tests $c\otimes v\in O^*\otimes J^*$ killing all values of $\psi$. Suppose the $c$'s span a space $C$ of dimension at least three. Write

$$
G=\{i:c W_i v\ne0\text{ for a general test}\},\quad T=G^c,\qquad
 R=\{M\in L:a_i(M)=0\ (i\in G)\},\quad d=\dim R.
$$

Complements here are taken in the 38 active labels. By the product on unrestricted $B$, every member of $R$ has image in $C^\perp$. If $\dim C=4$ then $d=0$. If $\dim C=3$ then $d\le2$ by [the three-dimensional test bound](../planes/three-test-columns.md).

For general $c$ in the family and general $y$, take a generator $a$ of the line

$$
P_y\cap H,\qquad P_y=\langle Ay,Ny\rangle^\perp,\quad H=\ker c .
$$

We will use that **all** 38 first reads at $a y$ are nonzero.

To see this, first fix a general $y$. No active form vanishes on all $P_y y$, since the general radial matrices span $L$ by [the simultaneous system](universal-system.md) §2. The $c$'s restrict to a spanning family in $P_y^*$. Otherwise $C$ has dimension three and contains $\langle Ay,Ny\rangle$ for general $y$, contrary to full combined image. As the family is irreducible, the restricted projective directions are dense in the projective line. Thus $a$ runs through a dense set of directions in $P_y$. This proves the assertion, which holds on a dense open of the product of the parameter spaces and hence also with general $c$ chosen first.

## 2. A rank bound for the labels missed by the test

For fixed general $c,y$ put

$$
\mathcal A=V(K\otimes J)+F(H\otimes\mathscr E_y),\qquad
 L_c=\{M\in L:cM=0\}.
$$

Here $\dim\mathcal A=28$ by [the radial kernel formula](../planes/radial-kernel.md) §1. Indeed the kernel modulo $V$ on $O\otimes\mathscr E_y$ lies on $P_y$ and has no nonzero tensor of rank one. Since $H\cap P_y$ is a line, the restriction is injective modulo $V$. The dimension of $L_c$ is ten by absence of rank-one anchors.

For any $v$ for which $(c,v)$ is one of our tests, the vectors

$$
(cW_i v\, a_i(M))_i,\qquad M\in L_c,
$$

lie in the annihilator of $\mathcal A$. For a general pair they span $10-d$ dimensions supported in $G$. In addition, every scalar component of $c W D_{a y}$ annihilates $\mathcal A$, since $a\in H$ and $y p(\mathscr E_y)=0$. By §1 the restriction of these latter vectors to the positions in $T$ has rank

$$
\delta=\dim\langle cW_i:i\in T\rangle .
$$

As $\mathcal A^\perp$ has dimension ten, it follows that

$$
\delta\le d.                         \tag{1}
$$

If $\dim C=4$ this rules out any nonempty $T$, since $cW_i=0$ for a spanning family of $c$'s on every such label.

If equality holds in (1), the space of relations in $\mathcal A^\perp$ supported in $G$ has dimension exactly $10-d$. Keeping $c$ fixed, the displayed spaces of relations for all general $v$ in the fiber are then the same.

## 3. Equality with three independent test rows

Suppose $\dim C=3$, the tests are all pairs in $C\times P$ for a fixed three-space $P\subset J^*$ (omitting zero), and $\delta=d=1$. We show that this is impossible.

For general $c$ partition $G$ by proportionality of the nonzero forms

$$
v\longmapsto cW_i v\quad(v\in P).
$$

The partition is constant on a dense open by the two-minor conditions. Write $g$ for its groups. Consider $D=\{(a_i(M))_{i\in G}:M\in L_c\}$, of dimension nine. By equality in §2 it is invariant under the diagonal matrix with entries

$$
\frac{cW_i v}{cW_i v'}
$$

for two general choices $v,v'\in P$. These entries are equal precisely within the groups. Each coordinate projection onto a group is a polynomial in this diagonal matrix, so $D$ is the direct sum of its group projections.

In $L^*$ let $D_g=\langle a_i:i\in g\rangle$ and

$$
e_g=\dim(D_g\cap (c\otimes K)|_L),\qquad m_g=\dim D_g-e_g .
$$

The numbers are constant for general $c$, and $m_g$ is the rank on $L_c$. The splitting gives $\sum_g m_g=9$. Moreover $m_g\ge e_g$. For three independent general $c$'s the corresponding subspaces of $c\otimes K$ lifting the intersections have direct sum of dimension $3e_g$. Restriction to $L$ loses at most one dimension by full combined image of $S$, so $\dim D_g\ge3e_g-1$. This proves the inequality for $e_g\ge1$, and it holds also for zero.

Write $cW_i v=b_i\lambda_g(v)$ on $P$ for $i\in g$. For $M\in L$ the equality in the dual of the second slot reads

$$
cM\otimes v=\sum_g\lambda_g(v)\,B_g(M),\qquad
                  B_g(M)=\sum_{i\in g} b_i a_i(M)V_i.
$$

Each $B_g$ vanishes on $L_c$. Indeed for $M\in L_c$ one may retain its coordinates in just $g$ and set all others in $G$ to zero by replacing $M$ with another member of $L_c$, using the splitting of $D$. Hence the coordinate forms of $B_g$ belong to $D_g\cap(c\otimes K)|_L$, and $\operatorname{rank} B_g\le e_g$. But $cM$ runs through $K^*$ and $v$ through $P$, so

$$
12\le\sum_g e_g\le\sum_g m_g=9 ,
$$

a contradiction.

## 4. Application to a pure point

Suppose a pure point has nonzero row. By [the pure word calculation](../quadrics/core-cut.md) §1 and [the nine-dimensional estimate](../quadrics/nine27.md) §3, in a suitable gauge its nonempty support $I$ satisfies

$$
\psi(O,O)\subset\mathcal Y=\langle W_i:i\in I\rangle,\qquad
 O\otimes j\subset\mathcal Y,\quad 0\ne j\in J,\qquad
                     \dim\mathcal Y=4+t\le |I|-1\le7 .
$$

Set $\overline J=J/\langle j\rangle$, $P=j^\perp$, and denote the projection of $\mathcal Y$ to $O\otimes\overline J$ by $Y'$. Look for $c$'s such that

$$
Y'\to\overline J,\qquad Z\longmapsto c Z
$$

has rank $b<3$. If $t<3$ this holds for every $c$. If $t=3$ the condition is the vanishing of a homogeneous cubic on $O^*$. Thus there is an irreducible projective component with vector span $C$ of dimension at least three, including the possibility of the full projective space. On the open set of constant general rank take all nonzero $v\in P$ annihilating $c Y'$. These form an irreducible family over that set since they come from a vector bundle. All these product tests annihilate $\mathcal Y$. We have $I\subset T$, so $\delta\ge1+b$ since $c\mathcal Y$ contains $j$ and projects onto $cY'$.

Now (1) excludes $\dim C=4$. Thus $\dim C=3$, and the chosen component is the full plane $\mathbb P C$. If $b=2$, then $3\le\delta\le d\le2$. If $b\le1$ there is at least a plane of test rows for each general $c$, so [the strengthened bound](../planes/three-test-columns.md) §3 gives $d\le1$. This forces $b=0,\ d=\delta=1$. The family is then dense in the product of the two projective planes of $C$ and $P$, all of which consists of tests annihilating $\mathcal Y$ by closedness. This is exactly the impossibility proved in §3. The proposition follows.

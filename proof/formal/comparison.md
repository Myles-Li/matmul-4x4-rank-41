# The last contradiction from two words

We use the fixed spaces of the [previous chapter](envelope.md). Let $x,p\in O$ be a basis of the radial plane $P_y=\{a:ay\in L\}$ and write $D=H\cap\ker y$. For each tensor $T_u$ in the two-space $N$, indexed by its local pair $u$, take the canonical word $w_u$ obtained by dividing the second read of the first member of the pair by the first read of $xy$ at the active labels. The dependence on $u$ is linear. We have


$$
D_{xy}w_u=V(B_1),\qquad D_{py}w_u=V(B_2).
$$


For a nonzero pair its two matrices $B_1,B_2$ have columns spanning $D$, since the kernel of $c\mapsto(cB_1,cB_2)$ is precisely $\langle y,q\rangle$.

## Six first inputs

Use the space $P=O\oplus P_y$ of dimension six, and put $\tau(a,b)=b$. With $v=(a,b)$ write $M_v=a q+b y$. These are first matrices in $L$, and $v\mapsto M_v$ is injective. Write $P_0=\ker\tau$, of dimension four. For $u\in N$ put


$$
A_u(v)=D_{M_v}w_u=V(B_{M_v}(T_u)).
$$


The second equality holds because every row of $M_v$ is killed by $T_u$. Thus the images of all $A_u$ lie in one space of dimension at most six, the recorded image of $W_*\cap(D\otimes J)$.

If $D_Mw_u=0$, $M\in L$, then $M B_1=M B_2=0$ by commuting the diagonal reads and multiplying out. Hence $M$ kills $D$. In fact **every** such $M$ kills $H$. To justify this, fix a possible support $I$ of $w_u$ and let $K_I\subset K$ be the common kernel of the first matrices in $L$ with all reads in $I$ zero. This is a fixed space. If $D\subset K_I$ and $H\not\subset K_I$, then $H\cap K_I=D$, so $y\in(H\cap K_I)^\perp$, a fixed proper subspace. These finitely many subspaces were avoided in the choice of $y$. In particular $\ker A_u\subset P_0$ for $u\ne0$. See `NineSupport`, `NineTests` and `NineKernel`.

## Two consequences of support counts

Let $I_0$ consist of the active coordinates missing from $w_u$. Put


$$
U_I=\{a\in O:a_i(a q)=0\text{ for }i\notin I\},\qquad
 Z_I=\{B\in H\otimes J:V_i(B)=0\text{ for }i\in I\}.
$$


The two inactive first reads already vanish on every $a q$. Delete from $I_0$ the labels whose first reads vanish on $U_{I_0}q$, obtaining $I$. This leaves $U_I=U_{I_0}$. Put $t=\dim U_I$ and $Z_I^0=Z_I\cap(D\otimes J)$. The kernel estimate above shows that $\dim\ker A_u\le t$. Also $A_u(P)\subset V(Z_I^0)$. Both $B_1,B_2$ belong to $Z_I$, so its column span contains $D$.

Two [support estimates](supports.md) will be used. For $t\ge2$ we have $\dim Z_I^0+t\le6$. For $t=4$, $\dim Z_I^0\ge2$ and column span containing $D$ are incompatible. Evaluation at $y$ has maximal rank on all the finitely many $Z_I$. It follows at once that **no nonzero member** has $P_0\subset\ker A_u$. Otherwise $t=4$ and $\operatorname{rank} A_u\ge2$.

Choose independent $u,v\in N$, with the support of $w_v$ contained in that of $w_u$, by adding a general multiple of $v$ to the first choice of $u$. Set $A=A_u$, $B=A_v$. Then $B(P)$ also lies in $V(Z_I^0)$. We claim $B(P)\not\subset A(P)$.

Suppose the inclusion holds. Choose $a\notin P_0$ with support of $Aa$ minimal under inclusion, and take $x$ with $Ax=Ba$. The support of $Ax$ lies in that of $Aa$ by the diagonal formula and the support choice. For every $i$ with $(Aa)_i\ne0$, let $c_i=(Ax)_i/(Aa)_i$. The smaller support of $A(x-c_i a)$ forces $x-c_i a\in P_0$. All $c_i$ therefore coincide, and there is at least one such $i$. Thus $Ba=cAa$, contradicting $\ker A_{v-cu}\subset P_0$.

Now $\dim Z_I^0\ge\operatorname{rank} A+1\ge7-t$. The first support estimate gives $t\le1$, and hence $\operatorname{rank} A\ge5$. These steps use `HorizontalDiagonal`, `NinePricesLocal` and `NineFive`.

## Interchanging two matched pairs

Write $Ax=By_1,\ Az=Ba$ for two equalities of words, with $x,y_1,z,a\in P$. For any coordinate of $\tau$, denoted by $\sigma$, the key identity is


$$
\sigma(x)Aa+\sigma(a)Ax=\sigma(z)Ay_1+\sigma(y_1)Az. \tag{1}
$$


Here is the calculation. For arbitrary $c\in K^*$, use the first variation on the fixed space with the support of $w_u$ prescribed. It gives a tensor $U$ killing $q$, with $Uy=T_uc$, carried by a word $w'$ supported in the support of $w_u$. Multiplying the two matched equalities at each label and cancelling the nonzero entry of $w_u$ where needed gives


$$
D_{M_x}D_{M_a}w'=D_{M_z}D_{M_{y_1}}w'.
$$


Indeed at a label where $w_u\ne0$, the two reads at $M_x,M_z$ equal the corresponding reads at $M_{y_1},M_a$ multiplied by the same scalar $w_v/w_u$. Apply the output map to this equality. For the left side the carried-word identity gives


$$
\tau(x)\otimes R_{T_uc}(M_a)+\tau(a)\otimes R_{T_uc}(M_x).
$$


The first summand comes from $M_x B_{M_a}(U)$. The other comes from applying the simultaneous equation to $F(\tau(a),T_uc)$. Its correction vanishes since $T_u q=T_u y=0$ and the two contractions interchange. The right side gives the same expression with $z,y_1$. Project to the chosen coordinate of $O$. Since $R_{T_uc}(M)=c B_M(T_u)$ and $c$ was arbitrary, we have an equality of second-input matrices. Applying $V$ proves (1). See `NineCut`, `NineQuadratic` and `NineCross`.

## A scalar on a four-space

Put $P'=B^{-1}(A(P))$. Both images lie in a common six-space, and $A$ has rank at least five, so $\dim P'\ge5$. Choose $y_1\in P'$ with $\tau(y_1)\ne0$, take $x$ with $Ax=By_1$, and fix a coordinate $\sigma$ with $\sigma(y_1)\ne0$. Then


$$
J_0=P'\cap\ker\sigma,\qquad \dim J_0\ge4,\qquad \dim A(J_0)\ge3.
$$


For $a\in J_0$ and $Az=Ba$ we have $\sigma(z)=0$. Indeed comparison with every other match $Az'=Ba'$, $a'\in J_0$, gives $\sigma(z)Aa'=\sigma(z')Aa$. A nonzero $\sigma(z)$ would put $A(J_0)$ in a space of dimension at most one.

Apply (1) with the chosen $x,y_1$. It follows that $Ba=cAa$ on $J_0$, where $c=\sigma(x)/\sigma(y_1)$. Thus


$$
J_0\subset\ker A_{v-cu}\subset P_0.
$$


Dimensions force $J_0=P_0$. But $v-cu\ne0$, and no such member can vanish on all of $P_0$. This contradiction excludes the remaining system. The comparison is formalized in `NineMatch` and `NineRatio`. The application in `NineExclusion` proves `Rank41.Nine.no_forty`. Finally `Lower41` passes from exact length forty to all lengths and the rational coefficient predicate.

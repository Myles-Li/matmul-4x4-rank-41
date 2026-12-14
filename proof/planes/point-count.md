# Counting the ordinary polar contributions

We work in the five-dimensional case of [the simultaneous system](../core/universal-system.md) and [the two-projection reduction](../core/two-projections.md). On a horizontal component as in [the row calculation](point-rows.md) §2, assume four generic rows and square rank 21 on the generic word support $I$. The general horizontal word belongs to the simultaneous family, as follows from the contraction description on the general baseline. We use the notation $a,b,\rho,A$ of the row calculation.

## 1. The missing output test

Use a local parameter at a point of the normalization, and write

$$
I_l=\{i\in I:\operatorname{ord}(u_i)\le l\},\qquad l\ge0 .
$$

The local contribution to $\rho$ is

$$
\sum_{l\ge0}(16-\operatorname{rank}W_{I_l}).       \tag{1}
$$

Indeed $A$ has the same image as the matrix of columns $u_i W_i$, before passing to the quotient $B$. By elementary divisors the length is the minimum order of a nonzero sixteen-minor. It is the minimum weight of an output basis with weights $\operatorname{ord}(u_i)$. Every such basis uses at least $16-\operatorname{rank}W_{I_l}$ indices outside $I_l$, and extending bases along the increasing chain attains all these bounds at once.

Call a deficient layer $I_l$ ordinary here if there is a six-space $E_0\subset D\otimes J$ such that
* all the active second reads $V_i$ outside $I_l$ kill $E_0$,
* the output span on $I_l$ contains $O\otimes J_0$, where $J_0$ is the total row space of $E_0$.

At an injective physical lift use $E_0=\mathcal H(X_D)$. Both properties follow from $D_Mu=V(\mathcal H(M))$ and $W D_ND_Mu=N\mathcal H(M)$, since $N|_D$ for $N\in L$ is arbitrary. The same proof works with a saturated six-space obtained by taking regular linear combinations locally, dividing by a parameter to orders at most $l$, and specializing. These operations still give zero on all indices outside $I_l$. We count only the ordinary layers, leaving any others to a separate local estimate.

Since the layer is deficient and $\dim E_0=6$, the space $J_0$ has dimension three and $E_0=D\otimes J_0$. Thus every nonzero missing test is $c\otimes v$, where $c\in O^*$ and $v\in J^*$ spans $J_0^\perp$. In particular $J_0$ is determined by the support $I_l$, so it is from a fixed finite list. For a label outside $I_l$, vanishing on $\langle k\rangle\otimes J_0$ implies vanishing on $K\otimes J_0$, since $k$ is general and the list finite. Hence

$$
V_i(B)=q_i Bv
$$

there. The whole original formula has at most five such labels by [the line bound](../pencil/rectangle32.md) §6.

For a fixed $v$, two independent $c$'s, even from different layers or different points, would require at least seven independent first reads on these labels. Indeed the two tests $c_j M B v$ require all of $\langle c_1,c_2\rangle\otimes K$ restricted to $L$, losing at most one dimension since the two-anchor space $S=L^\perp$ has a member of rank at least three. This is impossible. Thus the output rank on each ordinary deficient layer is fifteen, and the corresponding $c$ is unique up to scale for each $v$. Put

$$
G_v=\{i\text{ active}: cW_i v\ne0\}.
$$

The absence of rank-one anchors gives $cL=K^*$, so $4\le|G_v|\le5$. Every layer counted for $v$ omits this group.

Let $\rho_v$ be the total contribution of these layers for $v$ to (1). The set $I\cap G_v$ is nonempty since $W_I$ has rank sixteen. The coordinates $u_i$ for $i\in I\cap G_v$ have a common zero divisor of degree at least $\rho_v$. Indeed at each point the number of layers omitting the group is bounded by each of these orders. Thus

$$
\rho_v\le b .                          \tag{2}
$$


## 2. Two directions give two groups of four

Two distinct directions $v_1,v_2$ have disjoint groups, since the second reads are nonzero. Their reads are supported on the same two-plane of row tests. Each group therefore has exactly four labels by [the plane bound](../rectangles/rectangle-bounds.md) §5.

We recover the corresponding first reads in the **original forty-term formula**. Restrict the output tests to $O^*\otimes\langle v_1,v_2\rangle$. Their restrictions to the outputs of the 32 outside labels have rank at most six. Indeed when $Bv_1=Bv_2=0$, the eight selected terms vanish and these tests all give zero. If the rank were $h$, this would give $h$ independent relations among the 32 remaining first-times-second tensors. Removing $h$ terms still has to compute the full inner-two product up to a permutation of slots, which costs at least 26 by [the rectangular bounds](../rectangles/rectangle-bounds.md) §§1–3.

Consequently a space of tests $c'_1\otimes v_1+c'_2\otimes v_2$ of dimension at least two is computed by the two groups alone. Comparing the independent variables $Bv_1,Bv_2$ shows that every nonzero $c'_j$ requires the four original first reads on that group to span $c'_j\otimes K$. Thus each projection of the test space has dimension at most one. Both have dimension one, and the two single tests belong to this space. By the uniqueness argument of §1 on restricting to $L$, they are the original missing test lines $c_j\otimes v_j$.

For a single group now write $\rho_i'=cW_i v\ne0$. The identity $cM=\sum_{i\in G_v}\rho_i' a_i(M)q_i$ on the full first space shows that the $q_i$ form a basis. With dual basis $d_i$, rescale the first reads by $\rho_i'$, the outputs and word coordinates by $1/\rho_i'$. We have

$$
a_i(M)=cM d_i,\qquad V_i(B)=q_i Bv,\qquad c W_i v=1 .
                                                                    \tag{3}
$$

No other active label contributes to this test.

If there were three different directions, the three $c$'s would be independent. Otherwise twelve original first reads in (3) lie on one support plane, violating the plane bound again. Each group meets the generic support $I$ of a simultaneous word. Thus [the three-group obstruction](../systems/quartets.md) §§1–5 rules out three directions. That proof uses (3) and the nonvanishing hypothesis, independently of any pole or degree estimates here.

## 3. The four cubics for a group

Suppose there are two directions. Fix either group and use (3), with labels $1,\ldots,4$. We have $c X_D=D^\perp$ at a general point of the curve. Indeed for general $y$ on the general baseline the two anchors have independent values $Ay,Ny$ and $c\notin\langle Ay,Ny\rangle$. The latter holds because dependence modulo $c$ at general $y$ would give two pointwise dependent linear maps, one of rank at least two after taking a pencil combination. Comparing independent values and their sum gives constant proportionality, contradicting the absence of rank-one anchors. We can impose these open conditions for all groups simultaneously by the finite list of supports and uniqueness of $c$. On $Y=\ker y$ one can prescribe $M|_Y=x t$, with $t$ the restriction of a second generator of $D^\perp$, and lift into $X_D$ by the two independent anchor equations. Thus $cM|_Y$ runs through all multiples of $t$. Adding $x' y$ with $x'\perp Ay,Ny$ adjusts the remaining component arbitrarily.

The identity $W D_M^2u=M\mathcal H(M)=0$ for $M\in X_D$, paired with $c\otimes v$, gives

$$
\sum_{i=1}^4 u_i(d_i|_{D^\perp})^2=0 .            \tag{4}
$$

Write $D=\langle k,w\rangle$ and put $\sigma_i=q_i(w)/q_i(k)$, where all denominators are nonzero by generality. The four coordinates modulo a common constant, then projectivized, parametrize the plane of all $D$'s through $k$. The two-minor on indices $i,j$ of the restricted $d$'s is proportional by complementary minors to $(q_l\wedge q_t)(k,w)$ for the complementary indices $l,t$. This is a nonzero constant times $\sigma_l-\sigma_t$, up to a common factor from the choice of frames. The determinant of the squares of three binary linear forms is a fixed nonzero multiple of the product of their three pairwise minors, by alternation and degree. Therefore the four signed three-minors of (4) are, up to individual nonzero constant factors and a common factor, the four cubics

$$
\prod_{j\ne i}(\sigma_i-\sigma_j).
$$

Their only base points are the three partitions into two equal pairs, since each entry must have a companion and all four cannot coincide. Each local ideal is generated by the two within-pair differences, as the cross-pair differences are units. The three reduced points are noncollinear, represented modulo constants by $(1,1,0,0),(1,0,1,0),(1,0,0,1)$. Thus the three-minors give the unique projective relation in (4) at a general point of the component.

On the normalization of the plane curve, if $a=1$ at most two base points occur, each with order one. If $a\ge2$, each line joining a pair of base points cuts a divisor of degree $a$ and is in the base ideal at both points. Thus the sum of the common orders above the pair is at most $a$. Adding the three bounds gives total common order at most $\lfloor3a/2\rfloor$. It follows that the projective map given by these four coordinates has degree, measured by pullback of a hyperplane, at least

$$
e_1=1,\qquad e_a=\lceil3a/2\rceil
                                                   \quad(a\ge2).
$$

The same map is given by the four $u_i$, of degree $b$ and with common divisor of degree at least $\rho_v$ by §1. Consequently both directions satisfy $\rho_v\le b-e_a$.

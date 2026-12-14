# Two zero-row pure points are impossible

Use the complex forty-term setup of [the five-dimensional system](../core/two-projections.md) and the correction identities and gauge of [the hyperplane calculation](../planes/hyperplane-correction.md). The proof uses the disjoint selection of [the core cut](../quadrics/core-cut.md) §§2–4. We write $J$ for the four-dimensional row space, $L\subset\operatorname{Hom}(K,O)$ for the fourteen-dimensional first space, and $S\subset O^*\otimes K$ for its two-dimensional annihilator.

**Proposition.** At most one pure point can have zero row. Thus at least one point of [the two-point theorem](two-pure.md) has nonzero row.

Suppose two distinct points, represented by $z_1,z_2\in K$, both have zero row. For $\nu=1,2$ the corresponding tensor and word are

$$
z_\nu\otimes s_\nu,\qquad s_\nu=(z_\nu,\alpha_\nu)
                    \in K\oplus\mathbb C,\qquad u_\nu=\pi(z_\nu\otimes s_\nu).
$$

A zero row means $R_{s_\nu}|_{L_{z_\nu}}=0$, so a gauge can be chosen separately at each point with $R_{s_\nu}=0$ on $L$. Write $\psi_\nu$ for the correction in that gauge. Put $I_\nu=\operatorname{supp}u_\nu,\ m_\nu=|I_\nu|$, and $\mathcal Y_\nu=\langle W_i:i\in I_\nu\rangle$. The first word identity and then the square identity give

$$
a_i(M)=c_{\nu i}(Mz_\nu)\quad(i\in I_\nu),\qquad
 \psi_\nu(x,x)=\sum_{i\in I_\nu}(u_\nu)_i c_{\nu i}(x)^2 W_i.
                                                           \tag{1}
$$

Here $M\in L,\ x\in O$.

By [the hyperplane calculation](../planes/hyperplane-correction.md) §§4–5, for either $\psi_\nu$ the following conditions hold.

* The $c_{\nu i}$ on $I_\nu$ have at least four distinct projective directions and span at least three dimensions.
* No plane $U\subset O$ satisfies $\psi_\nu(O,U)\subset U\otimes J$.

Also $m_\nu\le7$. Indeed all inputs with $V$-words supported on $I_\nu$ must have columns on $z_\nu$, by multiplication on $L_{z_\nu}$. At most one row on this line is supported there by [the physical row bound](../pencil/rows.md). The other labels therefore allow at least three second-input pivots on $z_\nu\otimes J$, and the ten-space $L_{z_\nu}$ costs at least 28. This gives $m_\nu\le38-3-28=7$. The argument below does not require a stronger one-point bound.

## 1. The two-column restriction

Put $D=\langle z_1,z_2\rangle,\ X=\{M\in L:MD=0\}$, and write

$$
a=\dim(S\cap(O^*\otimes D))\in\{0,1\},\qquad \dim X=6+a.
$$

There cannot be two dimensions in the intersection since the anchor pencil has a member of rank at least three. Put

$$
I=I_1\cup I_2,\quad m=|I|,\quad l=|I_1\cap I_2|,\qquad
 \mathcal B=\{B:V(B)\text{ supported on }I\},\quad d=\dim\mathcal B .
$$

We have $\mathcal B\subset D\otimes J$, since $X$ kills every such input and has no common kernel off $D$, by dimension. For $B=z_1\otimes j_1+z_2\otimes j_2$ in $\mathcal B$, let $J_\nu$ be the space of possible $j_\nu$, of dimension $d_\nu$. In particular $d\le d_1+d_2$.

The length bounds imply

$$
m\le8+d\quad(a=0),\qquad
                  m\le6+d\quad(a=1).                         \tag{2}
$$

In fact the outside active labels allow $8-d$ second-input pivots from $D\otimes J$. For $a=1$, the hyperplane in the four-by-two rectangle costs 24. For $a=0$, a six-space of full outer support in this rectangle costs at least 22 by [the additional rectangle estimates](../pencil/rows.md) §1, giving the bound. The only other possibility is a full three-by-two block with output columns in a fixed hyperplane. Its cost is at least 20. At least 24 of the original terms have first forms nonzero on $X$, since the others have projection rank at most two off the plane $D$, hence number at most sixteen by [the original-label caps](../rectangles/rectangle-bounds.md) §5. The outputs at these 24 or more positions have projected rank at least two off the output hyperplane by [the cap 23](../quadrics/radial12.md). These two additional output pivots can be used together with all $8-d$ second pivots. Indeed multiply the output-test corrections by the diagonal of a general member of $X$, on all $I^c$ among the active labels. They have rank at least two and are orthogonal to the second corrections, so disjoint coordinate bases may be selected, even if some further positions are inactive on $X$. This proves (2).

### The case $a=0$

Here $Mz_1,Mz_2$ are independently arbitrary, so $l=0$. Multiplying on $\mathcal B$ and varying only one column at a time gives

$$
O\otimes J_\nu\subset\mathcal Y_\nu .
$$

Hence $d_\nu\le1$. If $d_\nu=1$, we must have $m_\nu\ge5$. For equality to four, choose $B\in\mathcal B$ with $j_\nu\ne0$. The equation

$$
x\otimes j_\nu=\sum_{i\in I_\nu} V_i(B)c_{\nu i}(x)W_i
                                \qquad(x\in O)
$$

would be a decomposition of a rank-four map by four terms. Thus $W_i$ are multiples of $x_i\otimes j_\nu$ in a basis $x_i$ dual up to scale to the $c_{\nu i}$. Taking the plane $U$ spanned by two basis vectors gives $\psi_\nu(O,U)\subset U\otimes J$ by (1), impossible. It follows that

$$
8+d\ge m=m_1+m_2\ge8+d_1+d_2\ge8+d .
$$

In particular $m=8+d,\ m_\nu=4+d_\nu$.

### The case $a=1$

The allowed pair of values $x_\nu=Mz_\nu$ satisfies just one relation $f_1(x_1)+f_2(x_2)=0$ with $f_1,f_2$ independent by the absence of rank-one anchors. Every shared index has $c_{\nu i}$ proportional to $f_\nu$. Consequently there are at least three indices exclusive to each point, at least four each when $l=0$. Varying $x_\nu$ in $A_\nu=\ker f_\nu$ while the other value is zero gives

$$
A_\nu\otimes J_\nu
                \subset\langle W_i:i\in I_\nu\setminus I_{3-\nu}\rangle .
$$

When $d_\nu=1$ there must be at least four such exclusive labels. Indeed if only three, the rank-three identity on $A_\nu$ makes their outputs multiples of three basis vectors tensored by a fixed row, and the first forms restrict to the corresponding dual basis up to scale. The plane spanned by two of those basis vectors now yields the same forbidden condition since all the shared first directions vanish there. For $d_\nu\ge2$ the exclusive count is at least $3d_\nu>3+d_\nu$. Hence

$$
6+d\ge m\ge l+6+d_1+d_2\ge l+6+d .
$$

Thus $l=0,\ d_\nu=1,\ m_\nu=4,\ d=2,\ m=8$, using the four distinct directions at each point.

## 2. The difference between the two gauges

In both cases the supports are disjoint. The corrections differ by

$$
\psi_2(x,x)-\psi_1(x,x)=2x\otimes h(x)
$$

for $h:O\to J$ nonzero. Indeed if $h=0$, both $s_1,s_2$ are in the kernel of the common row map, impossible since its restriction to each general four-dimensional $E_y$ is injective and $\dim\mathcal S=5$.

Set $q=\operatorname{rank}h,\ e=4q-\binom q2,\ \mathcal Y=\mathcal Y_1+\mathcal Y_2$. The scalar quadrics in $x\otimes h(x)$ span $O^*\cdot\operatorname{im} h^*$, of dimension $e$. Thus $\mathcal Y$ contains their full vector-valued image span of dimension $e$. We have

$$
m\ge e+4-q,\qquad
                         \dim\mathcal Y\le m-4+q .                  \tag{3}
$$

In fact (1) puts those scalar quadrics in $C=\langle c_{\nu i}^2\rangle$. In particular the linear forms $c_{\nu i}$ jointly span $O^*$, since the products of any one nonzero linear form with all four variables use all variables. Thus their squares reduced modulo $\operatorname{im}h^*$ span at least $4-q$ dimensions, proving $\dim C\ge e+4-q$. The difference is a sum of $m$ products of these squares with the $W_i$, all with nonzero scalar factors. The rank inequality for composable maps gives $e\ge\dim C+\dim\mathcal Y-m$, proving (3).

We claim $q=1$. For $m=8$ this follows from (3). At $m=9$ only $q=2$ would remain. Then $a=0,\ d=1$, so $\mathcal Y$ contains a full $O\otimes j$ for some row $j\ne0$. Modulo that row, $h$ remains nonzero and its quadratic map has image span at least four, giving $\dim\mathcal Y\ge8$, contrary to (3). At $m=10$ we have $a=0,\ d=2$, and each $\mathcal Y_\nu$ is spanned by five labels and contains $O\otimes J_\nu$. If the two lines $J_\nu$ coincide, then $\dim\mathcal Y\le6$, so $q\ge2$ is impossible. Otherwise their span $J'$ is a plane. The eight-space $O\otimes J'$ lies in $\mathcal Y$, so $h$ must project to zero off $J'$, as a nonzero projection would add at least four dimensions. Thus $q\le2$, and (3) makes $\mathcal Y=O\otimes J'$. This would put ten outputs on a support plane. We have proved the claim.

Write $\operatorname{im}h=\langle j\rangle$. It follows that $O\otimes j\subset\mathcal Y$. For $m=8$, (3) gives $\dim\mathcal Y\le5$. For $m=9,10$, each nonzero $J_\nu$ equals $\langle j\rangle$ since (3) gives $\dim\mathcal Y\le7$. Thus the two corrections project to a common map $\bar\psi$ on $J/\langle j\rangle$ with image span at most one. Indeed when $m\ge9$, at least one five-label group contains the full four-space $O\otimes j$, and (1) holds on that group.

If $\bar\psi\ne0$, then $\dim\mathcal Y\le5$ also for $m=9,10$. Each five-label group has its output span modulo $j$ at most one, necessarily the line of $\bar\psi$. On any four-label group the squares $c_{\nu i}^2$ are independent, so (1) gives the same assertion. To see independence, take a basis of at least three of the forms. If a fourth is dependent on three others, its square has a nonzero mixed term since it is not proportional to any one of them.

## 3. The final cut

Use the first gauge. Let $Y_0=O\otimes j$ if $\bar\psi=0$, and $Y_0=\mathcal Y$ otherwise. Set $t=\dim Y_0-4$, thus $t=0$ or 1. Put

$$
H_0=\{u: W D_Mu\in Y_0\text{ for all }M\in L\},\quad
     h_0=\dim H_0,\qquad
     r=\dim\langle\bar R_s:s\in\mathcal S\rangle,
$$

where the bar denotes projection modulo $j$. Both $s_1,s_2$ lie in $\ker\bar R$, since the gauges differ only by a map with image on $j$. Thus $r\le3$, and $r\ge2$ by the injective radial identification on a general $E_y$, which loses at most two dimensions upon quotienting both rows by $j$. At $r=2$ the argument of [the core cut](../quadrics/core-cut.md) §2 gives $h_0\ge11$. Indeed two independent elements of $E_y\cap\ker\bar R$ give at least seven values modulo $V$, and $V(K\otimes j)\subset H_0$.

For $t=1$ we have $H_0\supset\mathbb C^I+V(K\otimes j)$, hence $h_0\ge m+4-d\ge10$. For $t=0$, the space $H_0$ contains $F(O\otimes\langle s_1,s_2\rangle)$ besides $V(K\otimes j)$. Their sum has dimension at least eight, since the plane of these two $s_\nu$'s meets $E_y$ nontrivially and any nonzero member of $E_y$ gives four independent values modulo $V$. Therefore

$$
h_0+2r\ge14+t,\qquad h_0+3r\ge17 .
$$


The disjoint-position and elimination proofs of [the core cut](../quadrics/core-cut.md) §§2–4 now apply verbatim, with $Y_0$ in place of that note's output subspace. To specify the hypotheses, $Y_0$ contains all correction outputs and $O\otimes j$ with excess dimension $t\le1$. The spaces $H_0+F(U\otimes\mathcal S)$ on general planes $U\subset O$ have dimension $h_0+2r$, and their total span has dimension at least $h_0+3r$ by using a general hyperplane. The free first matrices with image in a general $U$ have dimension six. The cited proof needs only these bounds and $V(K\otimes j)\subset H_0$. We obtain at most $38-(14+t)-6=18-t$ terms for the full two-by-three output rectangle when $t=0$ or a hyperplane there when $t=1$, contrary to the respective lower bounds 20 and 18. This proves the proposition.

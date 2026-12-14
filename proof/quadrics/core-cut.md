# A pure point with a nonzero row needs at least seven labels

Work over the complex numbers with the active length 38, inside the original forty-term table. Use the five-dimensional [simultaneous system](../core/universal-system.md), with notation as in [the hyperplane correction calculation](../planes/hyperplane-correction.md). We prove that the word of a pure point with nonzero row cannot have support of size at most six. More generally, the span of its supported output matrices must project to at least two dimensions modulo the full four-space on that row.

## 1. The pure word and its projected outputs

Write $z\in K$ for the nonzero inner column and choose the fifth coordinate so that $T_{z^2}=(z^2,0)$. Put $L_z=\{M\in L:Mz=0\}$. By hypothesis and the [row bound](../core/socle-rows.md) we have $R_z|_{L_z}=j\ell$ with $0\ne j\in J$ and a nonzero linear form $\ell$ on $L_z$. Extend $\ell$ to $L$. Since $M\mapsto Mz$ is surjective, the gauge of the hyperplane correction calculation allows us to arrange $R_z(M)=j\ell(M)$ on all of $L$. Use $\psi$ in this gauge and let $u=\pi(T_{z^2})$, $I=\operatorname{supp}u,\ k=|I|$. All coordinate supports refer to the active table.

The first word identity gives

$$
D_Mu=V(z\otimes j)\ell(M)+F(Mz,z).
$$

Consequently $V(z\otimes j)$ is supported on $I$, and for $i\in I$ we have

$$
a_i(M)=c_i(Mz)+d_i\ell(M),\qquad d_i u_i=V_i(z\otimes j).
$$

Here $F(a,z)_i=u_i c_i(a)$ on $I$ and $F(a,z)_i=0$ elsewhere. Set $\mathcal Y=\langle W_i:i\in I\rangle$. The product on $z\otimes j$ shows $\mathcal Y\supset O\otimes j$. On $L_z$ it also gives the nontrivial relation $\sum_{i\in I}d_i^2 u_i W_i=0$. Thus

$$
4+t=\dim\mathcal Y\le k-1,\qquad k\ge5+t.
$$

Moreover $\psi(O,O)\subset\mathcal Y$, by the output formula for $F(a,z)$ and surjectivity of $Mz$.

Assume for contradiction $t\le1$. Denote reduction modulo $j$ by an overbar and put

$$
r=\dim\langle\bar R_s:s\in E\rangle,\quad E=K\oplus\mathbb C\eta,
  \qquad H_0=\{w\in\mathbb C^{38}: WD_M w\in\mathcal Y\text{ for all }M\in L\},
  \qquad h=\dim H_0 .
$$


## 2. A large space of relations

We have $2\le r\le4$. The upper bound follows from $\bar R_z=0$. At a general radial direction $y$, the four-space $E_y$ is injected by its paired rows in $J\oplus J$. Reduction of the two rows modulo $j$ can lose at most two dimensions. Also

$$
h\ge k+3 .
$$

In fact $H_0$ contains both $\mathbb C^I$ and $V(K\otimes j)$. Their intersection has dimension one. If it had dimension at least two, the products with two independent physical columns on this row would require eight independent first coordinates on the original slot. Only $I$ and the two anchors could contribute. Their original first reads have rank at most $5+2=7$, by the formulas on $L$ in §1.

If $r=2$, we have the additional bound $h\ge11$. Choose a two-space $A\subset E_y\cap\ker\bar R$. Then $F(O\otimes A)\subset H_0$ by the simultaneous formula, as $\psi(O,O)\subset\mathcal Y$. Its image modulo $V$ has dimension at least seven. Indeed by the [radial kernel formula](../planes/radial-kernel.md) the kernel on $O\otimes A$ has dimension equal to the dimension of the space of rows $v$ with both $(v,0),(0,v)$ in the paired-row copy of $A$. This is at most one. Adding $V(K\otimes j)$ proves the bound.

For a general plane $U\subset O$ put

$$
D(U)=H_0+F(U\otimes E),\qquad D_{\rm all}=H_0+F(O\otimes E).
$$

Then

$$
\dim D(U)=h+2r\ge b,\qquad
  b=\begin{cases}14&t=0,\\15&t=1,\end{cases}
   \qquad \dim D_{\rm all}\ge h+3r\ge17 .                         \tag{1}
$$

Indeed the map $w\mapsto (M\mapsto WD_M w\bmod\mathcal Y)$ takes $F(a,s)$ to the class of $a\otimes\bar R_s$ modulo $\bar{\mathcal Y}$. The subspace $U\otimes(J/\langle j\rangle)$ meets the at-most-one-dimensional $\bar{\mathcal Y}$ trivially. The same statement holds for a general hyperplane in place of $U$, giving the second lower bound.

## 3. Disjoint choices of positions

Write $X_U=\{M\in L:\operatorname{im} M\subset U\}$. For general $U$, $\dim X_U=6$ and $L$ projects onto $\operatorname{Hom}(K,O/U)$. Failure would require an anchor combination supported on $U^\perp$, whereas the pencil contains only finitely many rank-two members and none of smaller positive rank.

We can choose disjoint sets of positions giving six independent first reads of $X_U$ and $b$ independent coordinate functionals on $D(U)$. By the [disjoint-basis criterion](disjoint.md), with the second matroid truncated at $b$, failure implies a subset $T$ of the 38 positions with

$$
d=\dim\{M\in X_U:a(M)\text{ supported on }T\}>0,\qquad
  c=\dim (D(U)|_{T^c})\le b+d-1-|T|.                             \tag{2}
$$

Indeed the criterion gives $|T|+(6-d)+\min(c,b)<6+b$, and $d\le|T|$. The case $d=0$ is impossible by (1).

By finiteness we may take $T,c,d$ fixed for general $U$. Put $c_0=\dim(H_0|_{T^c})$. Taking two general complementary planes $U$ yields

$$
17\le \dim D_{\rm all}
              \le |T|+2c-c_0\le 2(b+d-1)-|T|-c_0 .               \tag{3}
$$

The first matrices in $L$ supported on $T$ include two disjoint $d$-spaces by the same choice. For $d=1$ they have dimension at least three. To check this, the projective incidence of a nonzero such matrix with planes containing its image dominates the four-dimensional Grassmannian. Each fiber over a projective matrix has dimension at most two.

The minimum support sizes needed here are

$$
\begin{array}{c|rrrrrr}
        d&1&2&3&4&5&6\\ \hline
        |T|\text{ at least}&12&14&20&22&24&24 .
 \end{array}
$$

These are multiplication costs for spaces of dimensions at least $3,4,6,8,10,12$ in the first slot. The [small rectangle estimates](../rectangles/rectangle-bounds.md), §§1–3, give the first three. At dimension eight, use the dimension-preserving reduction there. A minimal format with side sum at least seven already costs 24. The other formats lie in a four-by-three rectangle up to transposition, so [the eight-dimensional bound](../pencil/rows.md), §1, gives 24 as well.

For $d\ge3$ this table contradicts (3), even at $b=15$. For $d=1,2$ and $|T|\le14$, there are at least 24 outside active labels, so $c_0\ge2$ by restriction of $V(K\otimes j)$. Here we use the original-label cap of 23 for projected rank at most one off a support hyperplane, recalled with its proof in [the twelve-output lemma](radial12.md). For $|T|=15$ we have at least $c_0\ge1$ by the hyperplane cap of 18. These inequalities and the table again contradict (3). When $|T|\ge16$, (3) is already impossible for $d\le2$. This proves the disjoint choice.

## 4. Elimination

Use all output tests annihilating $\mathcal Y+U\otimes J$. Every word in $D(U)$ gives a relation for these tests on $L$. Thus the $b$ positions can be eliminated by expressing their vectors of tested output products as linear combinations of the others. In the remaining formula choose a linear lift of first matrices in $\operatorname{Hom}(K,O/U)$ adjusting by $X_U$ to annul the six disjoint first pivots. This leaves at most $38-b-6$ terms.

The tests are all of the dual of $(O/U)\otimes(J/\langle j\rangle)$ when $t=0$, and a hyperplane when $t=1$. Restricting the second slot to three columns therefore yields the full two-by-three output rectangle or its hyperplane, with inner dimension four. Their costs are at least 20 and 18 respectively by [the rectangle estimates](../rectangles/rectangle-bounds.md), §§2–3, applied after cyclic permutation. But the remaining lengths are at most 18 and 17, respectively. This is impossible.

We conclude $t\ge2$, and hence $k\ge7$. The argument uses no tangent or multiplicity assumption on the point.

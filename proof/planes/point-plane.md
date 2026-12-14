# The quartic of planes through a general point

Work over $\mathbb C$ with $n=12,\ f=e=4$ and the notation and contractions of [the radial kernel calculation](radial-kernel.md). Let $X_D=\{M\in L:MD=0\}$ for a plane $D\subset K$. We use lines in vector spaces as the convention for projectivization.

## 1. The baseline and two bundles

Take a general plane $D_0\subset K$ and the line $\ell=\mathbb P(D_0^\perp)$. Extend the $U_y,\mathscr E_y$ over $\ell$ as saturated subbundles $U,\mathscr E$ of the respective trivial bundles. Write their degrees as $-d,-d'$. Thus $d$ is the Plücker degree of $U_y$ on a general line.

At every point of this line $Ay,Ny$ are independent, since the exceptional locus has dimension at most one by [Selection §4](../pencil/selection.md). The lift of $M|_{\ker y}=a b$ to $L$ can therefore be chosen regularly in local charts. The formulas

$$
A_b:U_y\longrightarrow\mathscr E_y,\qquad
       (A_b\lambda)(a)=[D_M\lambda],\quad M|_{\ker y}=a b
                                                                    \tag{1}
$$

extend throughout the line. Indeed $D_{a y}U_y\subset\operatorname{im}V$ for $a\in P_y$ extends by closedness, giving independence of the lift. The image condition in the saturated $\mathscr E$ extends by the same argument.

For $0\ne b\in D_0^\perp/\langle y\rangle$, this is an isomorphism everywhere. Otherwise a nonzero kernel vector $\lambda$ has $D_M\lambda$ physical for every $M\in X_{D_0}$. Using another general $y'$ on the same line gives $\lambda\in U_{y'}$ with $A_{b'}\lambda=0$ for a generator of $D_0^\perp/\langle y'\rangle$. This contradicts the general contraction isomorphism, since $D_0$ and the point on its line were chosen generally. As this quotient line bundle is $\mathcal O_\ell(1)$, we have

$$
U(1)\simeq\mathscr E,\qquad d=d'+4.             \tag{2}
$$


We also have $d\ge5$. This step uses **only** §§1–3 of [the simultaneous system](../core/universal-system.md), which require (1) at general $y$ and the general contraction isomorphism, independently of degrees. Formula (2) itself has already been proved without that system.

Indeed $d'\ge0$ since $\mathscr E$ is a subbundle of a trivial bundle. If $d'=0$ then the Grassmannian map of $\mathscr E_y$ is constant on a general line by the Plücker embedding, hence constant at general $y$ by considering lines through two general points. Let $E$ be the fixed four-space. In the simultaneous system $p(E)\subset(\ker y)\otimes\mathcal Q$ for every general $y$, so $p=0$. Thus

$$
W D_M F(a,s)=a\otimes R_s(M)
                   \qquad (a\in O,\ s\in E,\ M\in L).
$$

The four row maps $R_s$ for any basis of $E$ are independent by radial evaluation on $P_y$. Hence $F$ is injective on $O\otimes E$.

Take a general plane $U_0\subset O$. The space $X_0$ of first matrices in $L$ with image in $U_0$ has dimension six and $L$ projects onto $\operatorname{Hom}(K,O/U_0)$. Otherwise a rank-two anchor combination would have image $U_0^\perp$, impossible since the pencil has only finitely many rank-two members.

The first reads on $X_0$ and the coordinates of $F(U_0\otimes E)$ have disjoint bases. Otherwise [the coordinate criterion](../quadrics/disjoint.md) gives a subset $T$ supporting $j$ first directions from $X_0$ and $l$ directions from $F(U_0\otimes E)$, with $j,l>0,\ |T|\le j+l-1\le13$. We may keep $T,j,l$ fixed on a dense open set of $U_0$'s, since there are finitely many possible choices and the rank tests are constructible. Using two complementary such planes gives at least $2j$ independent first directions supported on $T$. If $j\ge2$, this costs at least fourteen terms by [the rectangular appendix §1](../rectangles/rectangle-bounds.md). If $j=1$, it costs at least eight, so $|T|=l=8$ and $F(U_0\otimes E)$ is supported on $T$. Two complementary planes would put the whole sixteen-space $F(O\otimes E)$ there, impossible.

Test the outputs modulo $U_0\otimes J$. The eight words in $F(U_0\otimes E)$ give relations eliminating the eight selected terms. Indeed each relation expresses zero as a linear combination of the maps $M\mapsto a_i(M)W_i\bmod U_0\otimes J$, so the corresponding second reads can be absorbed into the remaining terms. Then choose lifts of $K\to O/U_0$ adjusting by $X_0$ to annul the six selected first reads. This leaves at most $38-8-6=24$ terms for a full inner-two product, contradicting the [bound of 26](../rectangles/rectangle-bounds.md). This proves $d\ge5$.

## 2. The plane quartic

Choose a general point $[k]\in\mathbb P D_0$. All planes $D\subset K$ containing $k$ form the plane $\mathbb P(K/\langle k\rangle)$. Its blow-up at $D_0$ is

$$
\mathcal B=\{(D,[y]): k\in D,\ [y]\in\ell,\ D\subset\ker y\}.
$$

Write $H$ for the pullback of the line class of the plane and $h$ for the pullback of the point class of $\ell$. Thus $H^2=Hh=1,\ h^2=0$ in intersection numbers. On this surface $\langle y\rangle=\mathcal O(-h)$ and $D^\perp/\langle y\rangle=\mathcal O(h-H)$, using $\det D=\mathcal O(-H)$. Formula (1) gives

$$
\mathscr A:U\longrightarrow\mathscr E(H-h)\simeq U(H).
                                                                    \tag{3}
$$

This is invertible along the entire exceptional curve by §1. Its determinant, a section of $\mathcal O(4H)$, cuts out a plane quartic avoiding $D_0$. Each component therefore maps dominantly to the baseline $\ell$, since a fiber lies in a line through $D_0$.

At every point of the quartic, a kernel vector $\lambda$ gives

$$
D_M\lambda=V(H^\lambda(M)),\qquad H^\lambda(M)\in D\otimes J
                                            \quad(M\in X_D).         \tag{4}
$$

Indeed $X_D$ has dimension six, because its ambient eight-space contains all $a y$ before imposing the two anchor equations, which are independent there. Its restrictions to $\ker y$ are the $a b$ for $b$ a fixed generator of $D^\perp/\langle y\rangle$. Thus the existence of physical lifts follows from (1).

For each column of $H^\lambda$, its projection $g:X_D\to K/D$ satisfies $M g(N)=N g(M)$ by commuting the diagonal matrices. If $g$ has rank one, its five-dimensional kernel kills a nonzero direction in $K/D$, possible on at most a four-space of matrices. If it has rank two, its four-dimensional kernel kills all of $K/D$, also impossible. Thus $g=0$. Conversely when $y$ is general, every word satisfying (4) belongs to the kernel in (3) by evaluating first on $a y$ and then using (1).

## 3. Total degrees

On the projective bundle of lines $\mathbb P_{\mathcal B}(U)$ let $\xi=c_1(\mathcal O(1))$. Use the zero scheme $\Gamma$ of the induced section of $\mathcal O(1)\otimes U(H)$, parametrizing kernel lines of (3). Suppose the kernel has dimension one at the general point of each component and dimension at most two everywhere. Then $\Gamma$ has dimension one and is a local complete intersection, since four equations cut out a curve in a smooth fivefold. The associated cycle includes any vertical projective lines and all multiplicities. It satisfies

$$
\int_\Gamma H=4,\qquad
                     \int_\Gamma\xi=6+d\ge11.                      \tag{5}
$$


Indeed the top Chern class of the bundle of the section is

$$
(\xi+H)^4-dh(\xi+H)^3
       =\xi^4+(4H-dh)\xi^3+(6H^2-3dHh)\xi^2.
$$

The projective bundle relation gives pushforwards $1,dh,0$ for $\xi^3,\xi^4,\xi^5$, respectively, since $U$ comes from the line and $h^2=0$. Multiplying by $H$ and $\xi$ gives (5). The last inequality uses only the lower bound in §1.

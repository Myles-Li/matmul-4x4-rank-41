# Linear families of intrinsic words cannot occur

This lemma uses the [intrinsic setup at twelve simultaneous dimensions](planes38.md) through its §1. Let the intrinsic space $C_{D_0}$ be a line at a general plane $D_0\subset K$. Suppose on the plane of all $D_0$ inside a general hyperplane $Y$ this projective word map is induced by an injection

$$
\bigwedge^2Y\longrightarrow\mathbb C^{38}.
$$

Assume its values are intrinsic with joint radial columns $D_0$ for all these planes. We derive a contradiction on a single ten-dimensional section of the first slot.

## 1. Alternating forms and good planes

The general word depends rationally on $D_0$ by solving the defining equations. Pull it back to ordered spanning vectors $p,q$ of the plane. Take polynomial projective coordinates with all common factors removed. They are bihomogeneous in $p,q$, since scaling a variable preserves their ratios and a primitive representative is unique up to constant scaling. Fix general $p$ and restrict $q$ to a general projective line. The base locus is avoided, because it has codimension at least two in the product before specializing $p$, and the line avoids $p$. The span of this line and $p$ is a general $Y$ and the plane $D_0=\langle p,q\rangle$ moves linearly there, so the degree in $q$ equals one. The same holds for $p$. Replacing $q$ by $q+p$ preserves the projective word. Comparing bidegrees gives the word

$$
\omega(p,q)=(\omega_i(p,q))_{i=1}^{38}
$$

with alternating bilinear coordinates. On every $Y$ in some nonempty open the induced map on $\bigwedge^2Y$ is proportional to the given injection. This follows from equality on the dense open of its plane of directions, since every bivector in dimension three is decomposable. Call such $Y$ good, also including the stated radial and intrinsic hypotheses. A plane is good if a good $Y$ contains it.

For general $p$, every plane containing $p$ is good except possibly for $\langle p,v_a\rangle$ with $v_a$ in a finite fixed list. Indeed a bad plane gives a projective line in the complement of the good open in $\mathbb P(K^*)$, contained in the plane $p^\perp$. Every nonplanar irreducible component of this complement contains at most a one-dimensional family of lines. Otherwise a surface component has infinitely many lines through a general smooth point, so contains its tangent plane. A family of lines of dimension at most one can belong only to a family of planes of dimension at most two. A general $p^\perp$ avoids containing any of these lines. Each plane component gives just the intersection line of $p^\perp$ with some $v_a^\perp$.

Use such a general $p$ throughout. At any good $D_0\ni p$ the map $M\mapsto D_M\omega(p,q)$ is injective on $X_{D_0}$. The joint columns from the radial evaluations contain $p$, hence the total physical column space with that support constraint is $K$, by avoiding finitely many fixed proper spaces. Multiplication gives injectivity.

## 2. A simultaneous identity on one section

Put $Q=K/\langle p\rangle$ and choose a linear splitting to represent $q\in Q$ in $K$. Let

$$
L_p=\{M\in L:Mp=0\}.
$$

This space has dimension ten since $S$ contains no rank-one element. Evaluation $M\mapsto Mq$ from $L_p$ to $O$ is onto for every nonzero $q\in Q$. Indeed, the only possible failure would require a member of the original pencil supported on $\langle p,q\rangle$, and there are only finitely many such planes of rank-two members, missed by general $p$.

On $\mathbb P(Q)$ write $\mathcal H_q=\{M\in L_p:Mq=0\}$. This is a vector bundle of rank six. Its dual has exact sequence

$$
0\longrightarrow O^*\otimes\mathcal O(-1)
        \longrightarrow L_p^*\otimes\mathcal O
        \longrightarrow\mathcal H^*\longrightarrow0 .
$$

Two elementary facts follow. Every global section of $\mathcal H^*$ is induced by a fixed functional on $L_p$, since $\mathcal O(-1)$ on the projective plane has zero zeroth and first cohomology. For the latter vanishing one may split the Čech complex of the three standard charts into Laurent monomials. In degree $-1$ each has negative exponent on a nonempty proper subset of the coordinates, and the corresponding terms are the exact augmented simplex complex on the remaining coordinates, with a degree shift. Second, a bilinear function on $L_p\times Q$ vanishing whenever $Mq=0$ is a fixed linear function of $Mq$. This follows from the kernel in the displayed sequence twisted by $\mathcal O(1)$.

For $M\in\mathcal H_q$ and nonzero $q$, the vector $D_M\omega(p,q)$ has the form

$$
V(p\otimes a+q\otimes b).
$$

This holds at good planes and everywhere by the closed bundle condition. The coefficient $b$ is regular in the projective variable $q$, since the physical input depends linearly on $q$ and one extracts $b$ by projecting modulo $p$ and dividing by a nonzero coordinate of $q$. It is a section of $\mathcal H^*\otimes R$. Thus $b=r(M)$ for a fixed linear $r:L_p\to R$. Extend the other coefficient to a bilinear function $a(M,q)$ on $L_p\times Q$ by applying a fixed left inverse of $V$ to $D_M\omega(p,q)$ and taking its $p$ component along the chosen splitting. The second elementary fact gives one linear $F:O\to\mathbb C^{38}$ with

$$
D_M\omega(p,q)=V(p\otimes a(M,q)+q\otimes r(M))+F(Mq)
                         \qquad(M\in L_p,\ q\in Q).                 \tag{1}
$$


For $M\in\mathcal H_q$ and $N\in L_p$, commute $D_M,D_N$ on the word and apply $W$. This gives $WD_M F(Nq)=(Nq)\otimes r(M)$. As $Nq$ is arbitrary, the same equality with $Nq$ replaced by any $x\in O$ holds for all $M\in L_p$. Indeed the $\mathcal H_q$ span $L_p$, since a functional vanishing on them all is zero by the untwisted sequence. Applying $WD_M$ to (1) now gives

$$
\tfrac12 WD_M^2\omega(p,q)=(Mq)\otimes r(M).                \tag{2}
$$


## 3. Four independent rows

Suppose $\operatorname{rank}r\le3$. Then $H=\ker r$ has dimension at least seven. By (1) all the bilinear forms

$$
a_i|_H\otimes\omega_i(p,-)
$$

lie in a space of dimension at most eight, generated by the four components each of $Mq$ and $a(M,q)$. Call their nonzero members visible. At each good plane through $p$, their evaluations in $q$ span $H^*$. Indeed the vanishing of those evaluations on $M\in H$ gives $D_M\omega(p,q)=0$. The word support contains the two radial physical inputs with joint columns $\langle p,q\rangle$, so the same finite-support argument as in §1 gives $M=0$, even without first assuming $Mq=0$.

There must be at least two projectively distinct visible alternating forms, since otherwise their restrictions vanish along an entire projective line of $q$'s. Any two such forms have independent contractions by general $p$. Pointwise dependence would make their maps proportional by comparing two independent image values and their sum, using rank at least two. Their two visible bilinear forms are therefore independent. At the common zero of the two contractions on $\mathbb P(Q)$, the eight-dimensional bound drops to at most six on evaluation. This plane cannot be good, so the zero is represented by some $v_a$ of §1. Consequently both alternating forms have $v_a$ in their radicals. To justify this for general $p$, the list of pairs and the list of $v_a$'s are finite. Avoid all nonidentical equations $\omega_i(p,v_a)=0$ in advance.

Thus the projective radical lines of the visible forms meet pairwise. They either contain a common point or lie in a common plane, as seen by fixing two intersecting lines and testing the others against their span. If they have a common point $v$, then $D_M\omega(p,v)=0$ on $H$. The point is fixed independently of general $p$, since only finitely many subsets of the forms can occur and we may choose a point for each such subset. The span of the visible forms must have dimension eight, since the vanishing of a single visible contraction along a projective line containing good planes leaves dimension at least seven there. Thus the components of $Mq$ and $a(M,q)$ are in this span. In particular $Mv=0$ for all $M\in H$, impossible because $X_{\langle p,v\rangle}$ has dimension six.

In the remaining case the radicals lie in a fixed projective plane $\mathbb P(B_0)$. Every visible alternating form vanishes on $\bigwedge^2 B_0$. Every nonvisible index has either $a_i|_H=0$ or $\omega_i=0$, since $p$ is general. Therefore $D_M\omega(p',q')=0$ for every $M\in H$ and $p',q'\in B_0$. Planes $B_0\cap Y$ with $Y$ good span $B_0$, and their physical radial inputs have those joint columns. Multiplication forces $M B_0=0$ on $H$, impossible already in the full four-dimensional matrix space of maps killing $B_0$.

This proves $\operatorname{rank}r=4$.

## 4. Counting the squares

Let $U\subset L_p^*$ be the four-space of components of $r$. By (2) the span of the 38 squared first reads on $L_p$ contains $L_p^* U$, since the entries of $Mq$ over all $q$ span $L_p^*$ and one can select any component of $r$ independently. In a basis extending one of $U$, this space has dimension $10+4\cdot6=34$. All these squares and mixed products in the subspace vanish on the six-dimensional $\ker r$. The first reads separate points by multiplication, so six of their restrictions to $\ker r$ form a basis. The corresponding six squares are independent there. This gives at least $34+6=40$ dimensions from 38 squares, a contradiction.

# The corrected operator cannot have generic rank one at a plane normal

Consider the full-column tuple $(6,3,4,4,14)$. We use the corrected operators, the quadratic relation, both root identities and the radial-line argument of [the fourteen-dimensional calculation](../extensions/case18.md) §§1–5. The conclusion includes the constant-output-line case, which has a [separate shorter proof](one14.md). Generic rank two requires a separate argument.

## 1. The plane and its two-dimensional space of words

Let $K,O,J$ have dimension four, $M:K\to O$, and $B\in K\otimes J$. The anchors $A,N:K^*\to O^*$ have full combined image, no rank-one pencil member, and normal rank at least three. On $L=\langle A,N\rangle^\perp$, the 38 active coordinates give $W D_M V(B)=MB$. Here $V$ records second inputs, $W$ synthesizes outputs, and $D_M$ is the diagonal of first reads. Take a general $y\in K^*$, $Y=\ker y$, and a general plane $D\subset Y$ cut out by $b\in Y^*$. Set

$$
X=\{M\in L: MD=0\},\qquad M|_Y=s(M)b\quad(M\in X),\qquad
 P_y=\ker(s:X\to O).
$$

Then $\dim X=6,\ \dim P_y=2$, and $s$ is onto. For a basis $x_1y,x_2y$ of $P_y$, each word $u$ in the six-dimensional radial space $F$ gives $D_{x_j y}u=V(B_j(u))$, where $B_j(u)\in Y\otimes J$.

For $u\ne0$ the joint column space of $B_1(u),B_2(u)$ has dimension at least two by the [no-pure-pair theorem](../pencil/pure.md). The space $U_b\subset F$ for which these columns lie in $D$ has dimension two for general $b$. Its two words admit a simultaneous corrected lift with $R$ two-dimensional, $k:R\to\mathbb C^{38}$ fixed at $y$ and independent modulo $V(Y\otimes J)$. Write

$$
D_M u=V H_u(M)+k(\alpha_u(s(M))),\qquad H_u(M)\in D\otimes J,\qquad
 W D_M k(h)=G_b(s(M),h).
$$

Here $G_b$ depends linearly on $b$. In the remaining quotient case its classes on $R$ are independent at a general normal. The correction gives the same formula for any $M\in L$ with $M|_Y=a b'$, using $G_{b'}(a,h)$.

### No simultaneous kernel for the physical parts

For general $b$,

$$
\boxed{\ \bigcap_{u\in U_b}\ker H_u=0.\ }          \tag{1}
$$

This part works also if $G_b$ has rank two. Otherwise a nonzero $M(b)\in X$ with $D_{M(b)}U_b\subset k(R)$ can be chosen rationally on the plane of normals, by solving linear equations. Represent it by forms of degree $q\ge0$ with no common factor. Represent the Plücker line of $U_b$ by a primitive polynomial vector $p(b)$ of degree $d$. Here $d>0$ since distinct $b$'s up to scale give disjoint spaces by the no-pure-pair bound.

At the general point of **each** irreducible curve in the plane of normals, both representatives are nonzero. The Plücker point gives a two-plane in $F$, possibly smaller than the full kernel there, and the column conditions continue to hold by closedness. For every nonzero $u$ in this two-plane, $M\mapsto D_Mu$ is injective on $L$. Indeed all physical second inputs supported on $\operatorname{supp}u$ include the two radial lifts; their total column space contains $D$. The possible total column spaces form a finite set depending only on the support. A fixed proper one meets general $Y$ in at most a plane, so can contain only finitely many of the varying $D$'s. Thus the total column space is $K$. If $D_Mu=0$, the multiplication identity makes $M$ kill all those columns, proving injectivity. The same proof applies at general $b$.

Consequently $(\bigwedge^2 D_{M(b)})p(b)$ is nonzero at the general point of every curve. It lies in the fixed line $\bigwedge^2 k(R)$, so is a constant vector times a homogeneous polynomial of degree $2q+d>0$. Any such nonzero polynomial vanishes along a curve, a contradiction. This proves (1).

## 2. Two distinct roots and the common image formula

Suppose $G_b:O\otimes R\to O\otimes J$ generically has rank one. A linear space of rank-at-most-one maps has a common image line or a common functional factor, as follows by adding any two of its members. In the first case we may use [the common output proof](one14.md). In the second case

$$
G_b(s,h)=\xi_h(s)C_b,\quad C_b=\Gamma(b),\qquad
      W D_{M'} k(h)=\Gamma((\xi_h M')|_Y)\quad(M'\in L),               \tag{2}
$$

where $\xi:R\to O^*$ is a fixed injection and $\Gamma:Y^*\to O\otimes J$ is linear. In (2) the variable $M'$ denotes an arbitrary first input in $L$.

Let $Q\in\operatorname{Sym}^2 X$ span the quadratic relations on the first reads of the supported coordinates. As proved in [the rank-one derivative analysis](../extensions/case18.md), $Q$ is nonsingular on the two-space $s^*\xi(R)$. The symmetric binary pencil of coefficients of $\alpha_u$ is annihilated by this binary restriction of $Q$, so, as in [the two-root argument](one14.md), there are two independent words $u_1,u_2$ with

$$
\alpha_{u_j}(s)=\xi_{h_j}(s)h_j,\quad
 l_j=\xi_{h_j}s,\quad
 Q(l_j,l_j)=0,\quad Q(l_1,l_2)\ne0 ,
$$

where $h_1,h_2$ form a basis of $R$. Write $H_j=H_{u_j}$, $S=\operatorname{im}Q$, $S_0=Q s^*O^*$. By the overlap construction in the same arguments there exist $P,T:\mathbb C^2\to X$ with

$$
D_{Pa}u_1=D_{Ta}u_2,\quad
 S=\operatorname{im}P+\operatorname{im}T,\quad
 3\le\dim S\le4,\quad
 \operatorname{im}P\subset\ker l_1,\quad\operatorname{im}T\subset\ker l_2 .
$$

Every nonzero combination of $P,T$ is injective, and the two-dimensional common space in this display consists entirely of physical words because $h_1,h_2$ are independent. The derivative with $y$ fixed, [equation (5) there](../extensions/case18.md), gives

$$
H_j Q s^*\phi=d_j\otimes (\phi C_b),
                    \qquad 0\ne d_j\in D.                          \tag{3}
$$

Here $d_j$ absorbs the scalar arising from the motion of the root $h_j$. In particular (1) gives $\dim S_0=\operatorname{rank} C_b$.

## 3. Canceling the common derivative term

Let $i:X\to O\otimes D^\perp$ denote the quotient action. For an arbitrary tangent $B:D\to K/D$, vary the flag and its two roots, extending $M$ linearly with $\dot M|_D=-i(M)B$. The rank-one roots are distinct, so local choices can be made on a separable algebraic cover. Differentiate

$$
W D_M^2 u_j=l_j(M)^2 C_b .
$$

Pair with $Q$, reducing modulo $\langle C_b\rangle$. The right side disappears by isotropy. The term containing $\dot u_j$ disappears by fixed support. The two remaining terms, after division by two, give

$$
Q(i(M) B H_j(M))
   \equiv Q\big(l_j(M)\Gamma((\xi_{h_j}\dot M)|_Y)\big)
   \equiv -\overline\Gamma\big(\xi_{h_j}i(Q l_j) B\big)
                                 \pmod{\langle C_b\rangle}.         \tag{4}
$$

Here $\overline\Gamma:D^*\to(O\otimes J)/\langle C_b\rangle$ is induced by restriction from $Y$ to $D$, since $\Gamma(b)=C_b$. The covector $\xi_{h_j}i(Ql_j)$ vanishes on $Y/D$ by $Q(l_j,l_j)=0$. It equals $c_j y$ for a scalar $c_j$, so the same map of $B$ occurs on the right of (4) for both roots up to the factor $c_j$.

Take a nonzero pair $(a_1,a_2)$ with $\sum a_j c_j=0$, and let $w=\sum a_j u_j$. Equation (4) for all $B$ gives, after reordering,

$$
(i\otimes H_w)Q=C_b\otimes\tau,
                            \quad \tau\in D^\perp\otimes D .        \tag{5}
$$

The tensor is nonzero, since otherwise $D_S w$ lies in the two-space $k(R)$, violating faithfulness. The first support of $\tau$ lies in the space of $z\in D^\perp$ for which $\operatorname{im} C_b\subset\langle Az,Nz\rangle^\perp$, by contracting (5) against the two anchor equations. For a general $D$ any basis $y,z$ of $D^\perp$ gives four independent $Ay,Ny,Az,Nz$ by [complementarity](../extensions/case18.md). Thus this first support is one-dimensional and $\operatorname{rank} C_b\le2$. Also $H_w(S)$ has all its columns on a single line.

Since $Q(l_1,l_2)\ne0$ and $Q(l_j,l_j)=0$, the independent $Q l_1,Q l_2$ lie in $S_0$. Thus

$$
\dim S_0=\operatorname{rank} C_b=2 .
$$

By symmetry $\dim S_0=\dim S-\dim(S\cap P_y)$. As $D$ is held fixed and $y$ varies on $\mathbb P(D^\perp)$, $S$ stays fixed by uniqueness of $Q$ and the fixed support. It cannot contain $P_y$ for every general $y$. Indeed these radial two-planes span $X$. To see this choose a basis $y,z$ of $D^\perp$; the two equations for $P_{y+t z}$ on $O$ are $Ay+tAz, Ny+tNz$. In the dual basis to $Ay,Ny,Az,Nz$, the two kernel vectors are linear in $t$, one in each of two independent coordinate planes. Tensoring each with $y+t z$ produces three independent coefficients, six altogether. Consequently

$$
\dim S=3,\qquad \dim(S\cap P_y)=1 .
$$


## 4. The radial line

Now $P(\mathbb C^2)=S\cap\ker l_1$, $T(\mathbb C^2)=S\cap\ker l_2$. Their intersection is $S\cap P_y$; let $M_0$ span it. Put $A_0=Ql_1$, $A_1=Ql_2$. Then $A_0\in\operatorname{im}P$ and $A_1\in\operatorname{im}T$. Write $M_0=Pa=Tc$, with $a,c$ independent. Using $Q$ proportional to $PJ_2T^t-TJ_2P^t$ gives $A_0$ proportional to $Pc$ and $A_1$ to $Ta$. Indeed $l_1P=0$ and $J_2T^t l_1$ spans $\ker(l_1T)$; the other assertion is symmetric. By (3) and the physical overlap,

$$
H_1(M_0)\ \sim\ H_2(A_1)=d_2\otimes(\xi_{h_2} C_b),\qquad
       H_2(M_0)\ \sim\ H_1(A_0)=d_1\otimes(\xi_{h_1} C_b).
$$

The two row factors are independent since (3) has rank two on $S_0=\langle A_0,A_1\rangle$. If $d_1,d_2$ are independent, $H_w$ from (5) has column direction $a_1 d_1+a_2 d_2$ on $S_0$. But $H_w(M_0)$ has rank two if both coefficients are nonzero and has the other column direction if exactly one is nonzero. This contradicts (5). Thus $d_1,d_2$ span the same line $z\subset D$. In particular

$$
H_{U_b}(M_0)=z\otimes J_2(b)
$$

for a row plane $J_2(b)\subset J$.

We include the [radial-line argument](../extensions/case18.md) for this case. The paired rows span a four-space $E\subset J\oplus J$, with evaluation of rank three at a general radial direction. The evaluation at $M_0$ has rank at most two. Otherwise contract the two paired inputs for $U_b$ with a nonzero covector on $D$ killing $z$. The two resulting rows in $E$ would both lie in a kernel of dimension at most one. Some nonzero combination of the paired inputs would then have joint column space at most one, which is impossible. Only finitely many radial lines have such a drop, so at fixed general $Y$ the direction $M_0$ is fixed for general $b$.

The radial input at $M_0$ is injective on $F$: a nonzero word in its kernel would give an eigenword for the ratio of the two general radial diagonals, excluded by the finite-support argument in [the rank-one derivative analysis](../extensions/case18.md), §2. Its image is therefore all of $Y\otimes J_2$ for a fixed row plane $J_2$. The images of $U_b$ are $z\otimes J_2$, so the map from $D$ to $z$ is generically injective by the disjointness of distinct $U_b$. Thus its image is dense in $\mathbb P(Y)$.

Write the other radial input as a linear map $T_0:Y\otimes J_2\to Y\otimes J$. For general $z$ the columns of $z\otimes J_2$ and $T_0(z\otimes J_2)$ together span a plane. The upper bound extends to all $z$ by minors and the no-pure-pair result gives the lower bound everywhere. This defines a morphism $\mathbb P(Y)\to\mathbb P(Y^*)$ by taking the annihilator of that plane, locally using a nonzero two-minor.
Represent the morphism by three homogeneous forms $p_i$ of the same degree without common zeros, with $\sum z_i p_i(z)=0$. Degree zero is impossible. In degree one the associated alternating matrix in odd dimension is singular. In degree at least two the forms are a homogeneous system of parameters in the three-variable polynomial ring and hence a regular sequence. Reducing modulo $(p_1,p_2)$ shows $z_3\in(p_1,p_2)$, impossible by degree. This proves the claim.

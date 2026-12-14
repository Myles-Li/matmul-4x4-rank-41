# A single common output is impossible in the last fourteen-dimensional case

This addresses the full-column length-40 tuple $(f,r,e,g,n)=(6,3,4,4,14)$. Assume the independent corrected operators and the quadratic and derivative identities of [the fourteen-dimensional calculation](../extensions/case18.md) §§1–5. We prove that the joint image on the entire radial hyperplane cannot be a single line. The cases of larger joint image require separate arguments.

Let the first space be $L=\langle A,N\rangle^\perp\subset\operatorname{Hom}(K,O)$. Write $V$ for the physical second input reads, $W$ for output synthesis and $D_M$ for the diagonal first reads. Fix a general flag $D\subset Y=\ker y$ with dimensions two and three. Let $X=\{M\in L:MD=0\}$, of dimension six. Fix $b\in Y^*$ cutting out $D$. For $M\in X$ write $M|_Y=s(M)b$. Let $R$ be the two-dimensional extra quotient with its corrected lift $k$. Suppose that for every $M\in L$ and $h\in R$ we have

$$
W D_M k(h)\in \langle C_y\rangle .
$$

The nonzero output $C_y\in O\otimes J$ can depend on $y$. On $X$ write this expression as $\xi(s(M))(h)C_y$, where $\xi:O\to R^*$ is onto by independence. The lifted multiplication formula for the two-dimensional space of plane multipliers is

$$
D_M u=V H_u(M)+k(S_u\xi(s(M))),\qquad H_u(M)\in D\otimes J.
$$

The $S_u$ form a two-dimensional space of symmetric maps $R^*\to R$. For each nonzero $u$, the map $M\mapsto D_Mu$ on $X$ is injective.

## Both roots are needed

A nonzero symmetric $Q\in\operatorname{Sym}^2 X$ annihilating the squares of the supported first reads exists by taking the two-dimensional overlap below. The derivative lemma in [the rank-one branch analysis](../extensions/case18.md) says that its restriction to the two-dimensional space of forms $l_h(M)=\xi(s(M))(h)$ is nonsingular. In particular the pencil $S_u$ has two distinct rank-one members up to scale. Indeed, $W D_M^2u=\langle \xi(s(M)),S_u\xi(s(M))\rangle C_y$, so $Q$ annihilates this quadratic for each $u$. A projective line tangent to the binary rank-one conic at $h^2$ is spanned by $h^2$ and $h h'+h'h$ in symmetric tensor notation. This would give both $Q(l_h,l_h)=0$ and $Q(l_h,l_{h'})=0$, a contradiction.

Choose $u,v$ corresponding to $h^2,(h')^2$. Both choices extend locally on an algebraic cover of the flag space. Their two six-dimensional images are in $V(D\otimes J)+k(R)$ of dimension ten. Choose injections $P,T:\mathbb C^2\to X$ giving two common words

$$
D_{Pa}u=D_{Ta}v .
$$

For the invertible alternating matrix $J_2$, take $Q=PJ_2 T^t-TJ_2P^t$. Every nontrivial linear combination of $P,T$ is injective by faithfulness of the multipliers. Thus the two image planes are distinct. If they are disjoint, $Q$ has rank four. If they meet on a line, choose a basis with $Pe_1=Te_2$ and obtain the ternary quadratic with one square and one product, of rank three. In both cases

$$
S=\operatorname{im}Q=\operatorname{im}P+\operatorname{im}T .
$$

Each supported read kills the quadratic because the two rows it induces on $P,T$ are dependent. The choice of the two roots is compatible with this construction since the support is the union for the whole multiplier space.

## A common physical column

For either root $w$, the identity $W D_M^2 w=l(M)^2 C_y$ holds. Move $D$ along an arbitrary tangent $B:D\to K/D$, moving the flag and the root as well, and lift $M$ linearly so $\dot M|_D=-\bar M B$. Differentiating and pairing with $Q$ kills the term with $\dot w$ by fixed support and kills the term with $\dot C_y$ by $Q(l,l)=0$. Both $W D_{\dot M}k(h)$ and $W D_{\dot M}k(h')$ are multiples of $C_y$. It follows that $Q(\bar M B H_w(M))$ is a multiple of $C_y$ for every $B$. Equivalently, with $i:X\hookrightarrow O\otimes D^\perp$ the inclusion,

$$
(i\otimes H_w)Q=C_y\otimes \tau_w,\qquad
        \tau_w\in D^\perp\otimes D
$$

after reordering the factors. Here $\tau_w\ne0$ as $\ker H_w$ has dimension at most one and $\dim S\ge3$.

The $D^\perp$-support of each $\tau_w$ lies in

$$
\{z\in D^\perp : C_y^t A z=C_y^t N z=0\}.
$$

Indeed $i(X)\subset L$, so this follows by contraction of the displayed identity on each output and each physical column. This space is at most a line by [full-column complementarity](../extensions/case18.md), since $Ay,Ny,Az,Nz$ for a basis of a general $D^\perp$ span $O^*$. Hence there is one fixed $\eta\ne0$ for both roots with $\tau_w=\eta\otimes d_w$, $0\ne d_w\in D$.

In particular $H_w(S)\subset d_w\otimes J$. In the two common words the extra components along $k(h)$ and $k(h')$ must both vanish because the two lines in the quotient are distinct. For every nonzero $a$, faithfulness now gives

$$
0\ne H_u(Pa)=H_v(Ta)\in(d_u\otimes J)\cap(d_v\otimes J).
$$

Consequently $d_u,d_v$ are proportional. The full tensor identities, with the same $C_y$ and the same $\eta$, show that $H_u,H_v$ are proportional on $S$. A nonzero combination of the multipliers therefore has its entire $S$-image in $k(R)$, of dimension two. This contradicts injectivity on $S$, proving the claim.

# Three or four physical rows on a horizontal component

Work on the normalization $C$ of the reduced curve underlying a horizontal irreducible component of [the plane calculation](point-plane.md) §§2–3. Write $a=\deg H,\ b=\deg\xi$, so $1\le a\le4,\ b\ge0$. The plane $D$ is also the rank-two subbundle of $K\otimes\mathcal O_C$ containing the general constant line $\langle k\rangle$, with $D/\langle k\rangle=\mathcal O_C(-H)$. The tautological word has coordinates $u_i$ in $\mathcal O_C(\xi)$. With $X_D=\{M\in L:MD=0\}$, the lift of the word gives a bundle map

$$
D_Mu=V(\mathcal H(M)),\qquad
     \mathcal H:X\longrightarrow D\otimes J\otimes\mathcal O_C(\xi).
$$

Here $J$ is the four-dimensional physical row space. We have a bundle exact sequence

$$
0\longrightarrow X\longrightarrow L\otimes\mathcal O_C
            \longrightarrow O\otimes D^*\longrightarrow0 ,
$$

since the two anchor equations are independent on the eight-space of matrices killing $D$, by [the plane calculation](point-plane.md) §2. Thus $X$ has rank six and $\det X=\mathcal O_C(-4H)$, suppressing fixed determinant factors.

At a general point the word line is unique and $\mathcal H$ is injective by [two injective multipliers](two-tangents.md) §4. Indeed the component maps dominantly to the general baseline and therefore admits a good radial parameter at a general point. In particular its map to the reduced plane curve is birational, and $a$ is the degree of that plane curve.

In using generality, the intrinsic locus of planes supporting nonzero physical words is proper by the general contraction isomorphism. On the open set where $X_D$ has dimension six this is a closed rank condition. The incidence of a component of dimension three with $[k]\in\mathbb P D$ is irreducible of dimension four. A component giving a curve for general $[k]$ dominates the space of those points. Any fixed proper closed sublocus of its incidence has fibers of dimension at most zero at general $[k]$. Smaller components also give at most finitely many planes for general $[k]$. Thus an open condition valid for a general such $D$ followed by a general $[k]\in\mathbb P D$ holds at a general member of every corresponding horizontal curve for general $[k]$. In this use the kernel description agrees with the intrinsic one at general points by [the plane calculation](point-plane.md) §2.

## 1. Three rows force a loss of injectivity

The generic row span of the six-dimensional image has dimension at least three, since the column space has dimension two. If it has dimension three, let $R\subset J\otimes\mathcal O_C$ be the saturated row bundle, of degree $-r$. Then

$$
0\to X\xrightarrow{\mathcal H}D\otimes R(\xi)
                              \to T\to0
$$

has torsion cokernel of length $\delta=a+6b-2r$. Take the inverse image $X'$ of $\langle k\rangle\otimes R(\xi)$. Its rank is three. If $\delta'$ is the length of the image of this latter bundle in $T$, then

$$
-\deg X'=r-3b+\delta'\le(a+\delta)/2 .              \tag{1}
$$


If $a\ge2$, the reduced irreducible plane curve is contained in no line, so the planes $D$ span $K$. Thus $X'$ has no nonzero constant section. Any rank-$m$ subbundle of a trivial bundle with this property has degree at most $-m$. Indeed, as long as its rank is positive its fibers cannot be constant. A constant linear functional killing one fiber but nonzero on another gives a map to the trivial line with image of degree at most $-1$. Repeat on its kernel, which still has no nonzero constant section. Therefore (1) gives $\delta\ge6-a$. For $a=1$ parity gives $\delta>0$ as well. The lift must lose injectivity somewhere.

## 2. A degree bound from four rows

Suppose the generic row span has dimension four. Let $I$ be the generic support of $u$, and assume that the restriction to $I$ of the square map

$$
\Lambda:\operatorname{Sym}^2X\to\mathcal O_C^I,\qquad
         M\odot N\longmapsto (a_i(M)a_i(N))_{i\in I}
$$

has generic rank 21. For all $M\in X,\ N\in L$,

$$
W D_N D_M u=N\mathcal H(M).
$$

As $N|_D$ is arbitrary, the right sides span $O\otimes J$ at a general point. Thus $W_I$ has rank sixteen. When $N\in X$ the right side vanishes. Quotient the trivial bundle on $I$ by the saturation of the image of $\Lambda$, obtaining a bundle $B$. The resulting map

$$
A=W_I\operatorname{diag}(u|_I):
              B\longrightarrow O\otimes J\otimes\mathcal O_C(\xi)
$$

has generic rank sixteen. Consequently $37\le |I|\le38$.

Projecting $\mathcal H$ to $D/\langle k\rangle$ and twisting by $H$ gives

$$
h:X(H)\longrightarrow J\otimes\mathcal O_C(\xi).
$$

This is generically surjective. Fix a general plane $D$ first, as justified above. Otherwise the two-dimensional annihilator of the six-space in $D\otimes J$ would contain a nonzero $d\otimes v$ for every general $d\in D^*$, by varying the line $k$. A projective line containing infinitely many such points consists of rank-one tensors, by the two-minors. Since $d$ varies they share a fixed $v$, contradicting four rows.

There is a bundle map

$$
P:O\otimes X(H)\longrightarrow B,\qquad
 x\otimes M\otimes t\longmapsto
                 [(a_i(N)a_i(M))_{i\in I}],
$$

where $t\in(D/\langle k\rangle)^*$ and $N|_D=x t$. The choice of lift is immaterial by the definition of $B$, and local regular lifts exist by the initial exact sequence. Thus $AP=1_O\otimes h$.

If $|I|=38$, the kernel of $A$ is a line bundle. For a local frame of four selected vectors in $X(H)$, or more generally a local map $f:\mathcal O_C^4\to X(H)$, form the column

$$
\det(hf)b_0-P\big(1_O\otimes(f\operatorname{adj}(hf))\big)A b_0,
                       \qquad b_0\in B .                            \tag{2}
$$

We fix a volume form on $J$. This expression is alternating and multilinear in the four vectors by expansion of the cofactors, and its image under $A$ is zero. After precomposition from the label bundle it gives a map

$$
\mathcal O_C^I\otimes\bigwedge^4(X(H))
                              \longrightarrow(\ker A)(4\xi).
$$

It is generically nonzero, since one can choose $hf$ invertible and then take $0\ne b_0\in\ker A$ at a general point. Now $\bigwedge^4(X(H))=\bigwedge^2 X^*$ is globally generated by the initial exact sequence and the determinant of $X$. It follows that $\deg\ker A\ge-4b$.

Finally let $\rho=\operatorname{length}\operatorname{coker} A$. Since $\deg\operatorname{Sym}^2 X=7\deg X=-28a$, saturation gives $\deg B\le28a$. Using $\deg B=\deg\ker A+16b-\rho$, with zero kernel for 37 labels, we obtain

$$
12b\le28a+\rho\quad(|I|=38),\qquad
            16b\le28a+\rho\quad(|I|=37).                           \tag{3}
$$

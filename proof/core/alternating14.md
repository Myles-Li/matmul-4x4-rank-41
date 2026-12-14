# Moving image planes without a common line at simultaneous dimension fourteen

Use the [plane setup and the no-common-kernel lemma](normal14.md), §1, on the full-column tuple $(6,3,4,4,14)$. This note treats generic rank two for

$$
G_b:O\otimes R\to O\otimes J,\qquad b\in B=Y^*.
$$

Here $\dim B=3,\ \dim R=2$. We show that if the image planes vary with $b$, they must all contain one fixed line for general $b$ at this $Y$. All output lines in this statement are lines of matrices.

## 1. Reduction to a symmetric product in dimension two

By [the fixed row-space argument](../extensions/case18.md), the row planes cannot be fixed. Two general image planes must intersect: if disjoint, the rank of the sum equals the dimension of the sum of the two row spaces, at most two. A family of pairwise intersecting planes without a common line is contained in a three-space. Indeed a plane meeting two given distinct ones either contains their intersection or lies in their sum, and the family is irreducible. Suppose there is no common line. Write $Z$ for the total image, of dimension three.

Choose a primitive homogeneous normal to the image plane in $Z^*$ by taking the wedge of two columns and removing common factors. Its degree is at most two. In degree two all wedges of columns would be constant multiples of this normal by unique factorization, making the row plane constant. Degree zero makes the image constant. In degree one the normal is an isomorphism $B\to Z^*$, since the planes have no common line. Thus $G_b(s,h)$, as a linear function of $b$, is represented by an alternating matrix for each $s,h$. Equivalently there are an isomorphism $\Gamma:\bigwedge^2 B\to Z$ and a linear map $T:O\otimes R\to B$ with

$$
G_b(s,h)=\Gamma(b\wedge T(s,h)).
$$

The image of $T$ is all of $B$, since for image dimension at most two the row planes would be fixed.

Each $T_h=T(-,h)$ for $h\ne0$ has rank at least two. Rank zero contradicts independence. Rank one would give a fixed $h$ with $G_b(-,h)$ of rank one for every general $b$, impossible by [the moving-root lemma](../extensions/case18.md). Indeed by [the two-root decomposition](../extensions/case18.md) the only such projective $h$'s are the two roots, since their output and covector factors are both independent.

Rank three is also impossible. Otherwise $\ker T_h$ maps into $\langle b\rangle$ under every $T_k$ for each general $b$, since all $G_b(-,k)$ together use at most two covectors on $O$, used up by $G_b(-,h)$. Hence $\ker T_h\subset\ker T_k$, and each induced endomorphism of $B$ preserves every general line, hence is scalar. This contradicts independence.

For any two nonzero $h,k$, take $b$ outside their two image planes. The two-covector condition makes $\ker T_h=\ker T_k$. Thus $T$ factors through a surjection from a two-by-two tensor product to $B$ whose one-dimensional kernel contains no simple tensor. Identify the first factor with $R$ to make this kernel the alternating line. Now $B=\operatorname{Sym}^2R$ and

$$
G_b(s,h)=\Gamma(b\wedge\bar s h),          \tag{1}
$$

where $\bar s$ is the image of $s$ in the quotient $R$.

## 2. A transverse tangent for each root

Write $b=h_1h_2$ with $h_1,h_2$ independent. Equation (1) gives the two rank-one directions $h_j$, with output factors $C_j=\Gamma(b\wedge h_j^2)$. Write $\bar s=l_1(s)h_1+l_2(s)h_2$ and use the same symbols on $X$ by composition with $s$. For the associated basis of plane multipliers the quadratic identities are $W D_M^2 u_j=l_j(M)^2 C_j$, after normalization. Put $S=\operatorname{im}Q,\ S_0=Q s^*O^*$, where $Q$ is the unique quadratic relation. The [rank-one derivative identities](../extensions/case18.md) give

$$
H_j Q s^*\phi=d_j\otimes(\phi C_{3-j}),\quad d_j\in D .
$$

Here $d_j$ is a nonzero multiple of the covector measuring variation of $[h_j]$ with $b$, viewed in $D=(B/\langle b\rangle)^*$. In particular $d_1,d_2$ are independent, since $h_1,h_2$ vary independently. Explicitly $d_1$ kills the class of $h_1^2$, and $d_2$ kills that of $h_2^2$.

As in [the overlap construction](normal14.md), $H_1(S)$ and $H_2(S)$ have a common physical two-space. Their restrictions to $S_0$ have disjoint images. Thus $S_0\ne S$. Also $S$ depends only on $D$, and cannot contain the two-planes $P_y$ for all general $y$ over this $D$, as they span the six-space $X$ and $\dim S\le4$. By symmetry

$$
\dim(S\cap P_y)=\dim S-\dim S_0=1.
$$

Both $H_j(S)$ must therefore have a nonzero component transverse to $d_j\otimes J$. Otherwise the common physical space would have dimension at most one, by projecting the other image modulo its column line.

Set $t=h_j^2\in Y^*$. As $G_t(s,h_j)=\Gamma(h_j^2\wedge\bar s h_j)$, all its values lie in the line of $C_j$. Let $i:X\hookrightarrow O\otimes D^\perp$ be the inclusion. We claim that

$$
(i\otimes(t H_j))Q\in C_j\otimes D^\perp .           \tag{2}
$$

To check this, take an arbitrary tangent $D\to K/D$ of the form $v\otimes t|_D$, lift the flag and its simple root, and differentiate the quadratic identity. Extend $M$ linearly with $\dot M|_D=-i(M)v\, t|_D$. After pairing with $Q$, the derivative of $u_j$ disappears by fixed support, and the derivative of $C_j$ disappears by $Q(l_j,l_j)=0$. Modulo $C_j$ we have only the cross term with $D_{\dot M}$. Its part $l_j(M) W D_{\dot M} k(h_j)$ lies on $C_j$, because $\dot M|_Y=-i(M)v\,t+a b$ for some $a$, and both $G_t(-,h_j)$ and $G_b(-,h_j)$ land there. What remains says exactly that $Q(i(M)v,tH_j(M))$ lies on $C_j$ for every $v$, proving (2).

This tensor is nonzero by transversality. Its restriction to $Y$ in the $D^\perp$ factor vanishes, by the expression for $H_j Qs^*$ and $t d_j=0$. Thus it is a nonzero multiple of $C_j\otimes y$. Contracting on $J$ puts $(\operatorname{im} C_j)\otimes y$ inside $S\cap P_y$. Both outputs must have their columns on the same line. Now the common kernel of the two maps $H_jQs^*:O^*\to D\otimes J$ has codimension only one. By [the no-common-kernel lemma](normal14.md), $\dim S_0=1$, impossible since $Q$ is nonsingular on the two-space of forms $l_1,l_2$. This completes the exclusion.

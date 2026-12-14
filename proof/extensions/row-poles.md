# Controlling the denominator of a complementary minor

This is the pole estimate used for the [physical multiplier](physical-extra.md) and the [one-extra-word case](case13.md). All data are over $\mathbb C$. The estimate is independent of the dimension of the square-relation space.

## 1. Hypotheses and statement

Use a length-40 formula with 38 active labels, four-spaces $O,K,J$, a pencil $\langle A,N\rangle\subset\operatorname{Hom}(K^*,O^*)$ and $L=\langle A,N\rangle^\perp$. Assume full combined column support, normal rank at least three, and no nonzero pencil member of rank one. On the active labels the identity is

$$
W D_M V(B)=MB\qquad(M\in L,\ B\in K\otimes J).
$$

Here $D_M$ has diagonal entries $a_i(M)$, $V_i$ are the second reads and $W_i$ the output matrices. Denote synthesis on labels $S$ by $W_S$. Use the [five-label cap](../pencil/rectangle32.md) on original second reads in $K^*\otimes v$, for any nonzero $v\in J^*$.

For a general $Y=\ker y\subset K$ use $b\in Y^*$ as homogeneous coordinates for $D=\ker(b:Y\to\mathbb C)$. Put $X=\{M\in L:MD=0\}$. Restriction of $L$ to $Y$ is onto by independence of $Ay,Ny$, so its restriction to $D$ is onto for every $D\subset Y$. Fix a label set $G$, possibly empty. Let $\mathcal A$ be all active labels outside $G$ except for at most two permanently absent labels. Put $u_i=0$ at those absent labels. Assume the following conditions at every general $Y$, with $G,\mathcal A$ fixed.

* Each $u_i$ on $\mathcal A$ is a nonzero homogeneous polynomial in $b$ of degree $e\ge3$.
* A map $H:X\to D\otimes J$ is regular and injective at a general point and at the general point of each curve in the parameter plane. For every active $i\notin G$,

$$
V_i H(M)=u_i a_i(M).                 \tag{1}
$$

* At the general flag the rows of $H(X)$ together span $J$.

Project the output modulo $\operatorname{im}W_G$, denoting the projected columns by $W'_i$, and write $k=16-\operatorname{rank}W_G$. Then $Z=W'_{\mathcal A}\operatorname{diag}(u|_{\mathcal A})$ has full row rank $k$ over the function field. Indeed for $M\in X,\ M'\in L$, the product $M'H(M)$ modulo the projected-out space is obtained by applying $Z$ to the coordinatewise product of the two first-read vectors on $\mathcal A$. These products span the output by surjectivity on $D$ and full row span.

Suppose $\Omega$ represents the Plücker line of $\ker Z$ by homogeneous polynomials of degree $d$, allowing common factors. Complementary minors for $k$-element sets $S\subset\mathcal A$ give

$$
\Omega_{\mathcal A\setminus S}
                =\pm F_0\det W'_S\prod_{i\in S} u_i,
                      \qquad\deg F_0=d-ke.                       \tag{2}
$$

The same nonzero rational homogeneous function $F_0$ works for all sets because the complementary coordinates of the wedge of the rows of $Z$ represent the same Plücker line.

**Pole estimate.** The reduced denominator of $F_0$ has degree at most $9(e-3)$. Thus

$$
ke\le d+9(e-3).                    \tag{3}
$$

We prove this by counting at most nine distinct row directions, each with total pole degree at most $e-3$.

## 2. The labels of a missing row

Take an irreducible pole $p$ of order $h>0$, and put $S_p=G\cup\{i\in\mathcal A:p\nmid u_i\}$. By (2), $W_{S_p}$ cannot span all outputs. At the general point of $p=0$, the six-dimensional $H(X)$ has total row dimension at least three. The products $M'H(M)$ lie in $\operatorname{im}W_{S_p}$. They span $O$ tensored with that row space. Thus

$$
H(X)=D\otimes J_3,\qquad O\otimes J_3\subset\operatorname{im}W_{S_p}
$$

for a three-space $J_3\subset J$. Any nonzero test annihilating $\operatorname{im}W_{S_p}$ has the form $c\otimes v$, with $c\in O^*,v\in J^*$, and determines $J_3=\ker v$. Therefore $J_3$ is fixed for this label set.

By (1), each active second read outside $S_p$ kills $D\otimes J_3$. The planes on the curve span $Y$, so these reads kill $Y\otimes J_3$. They consequently kill $K\otimes J_3$, since the possible sets $S_p$ and corresponding $J_3$'s are finite and $Y$ is general. Thus all such reads lie in $K^*\otimes v$, giving at most five labels.

Two independent missing tests would use only these labels to compute $c_1^t M Bv,c_2^t M Bv$ on $L$. The first reads would need rank at least $8-2=6$, since $L$ has codimension two. Hence $\operatorname{rank} W_{S_p}=15$. Fix its unique annihilator up to scale and put $T=\{i:c^t W_i v\ne0\}$ among the active labels. Since $c^t L=K^*$ by absence of rank-one pencil members, $4\le |T|\le5$. For each $i\in T\cap\mathcal A$, adding $i$ completes an output basis modulo $G$ using $k-1$ indices with $p\nmid u_j$. By (2), $p^h\mid u_i$.

Absorb $c^t W_i v$ into $a_i$ for $i\in T$, dividing $u_i$ by the same constant. Write $V_i(B)=q_i Bv$ with $q_i\in K^*$. We obtain

$$
c^t M'=\sum_{i\in T}a_i(M')q_i\quad(M'\in L),\qquad
         q_i H(M)v=u_i a_i(M)\quad(M\in X,\ i\in T).              \tag{4}
$$

All $T,c,v,q_i$ here are fixed independently of the varying general flag. The first equality is the product tested against $c\otimes v$, and the second holds off the pole as well by (1). In particular for this fixed test we may use (4) at general $D$ in the full Grassmannian, by varying $Y$ as well. For degree counts we return to the chosen general $Y$.

## 3. Two systems of points on a projective line

Two fixed first reads independent on $L$ stay independent on a general $X$. Indeed, in the projective three-space spanned by their original representatives and the pencil, the rank-one locus has dimension at most one, since a projective surface would meet the pencil line. A rank-one matrix in this space kills at most a two-dimensional family of planes $D^\perp$, a rank-two matrix only one such plane, and higher ranks none. Their union has dimension at most three, whereas the Grassmannian has dimension four. A dependence on $X$ would put $D^\perp$ in that union. The same argument with just one active read shows its nonvanishing on general $X$.

Every label in $T$ belongs to $\mathcal A$. Otherwise some fixed $q_i$ in (4) kills the image of $H(-)v$, leaving it at most one-dimensional in general $D$. The first reads of $T\cap\mathcal A$ would be proportional on $X$, thus also on $L$. Together with at most two absent labels they cannot span the four dimensions required by (4). This argument also proves that $H(-)v$ has rank two.

We have $c^t X=D^\perp$. Indeed $Ay,Ny,Az,Nz$ are independent for a basis $y,z$ of general $D^\perp$, by the [complementarity argument](case18.md), §1. Every nonzero pencil combination on $D^\perp$ thus has rank two, so no rank-one constraint $c^t M d=0$ with $d\notin D$ can hold on $X$. Equation (4) shows that the $a_i|_X$ for $i\in T$ span precisely the two coordinates of $c^t M$.

There are consequently fixed vectors $d_i\in K$ with

$$
a_i(M')=c^t M'd_i\quad(M'\in L),
                  \qquad \sum_{i\in T}d_iq_i=1_K.                 \tag{5}
$$

For the first assertion project each representing matrix and $A,N$ modulo the line $\langle c\rangle\subset O^*$. The projected $A,N$ have independent evaluations at general $y$. Otherwise their pointwise dependence and the normal rank at least three before projection give a nontrivial combination of original rank at most one. On a general plane $D^\perp=\langle y,z\rangle$, the projected representative belongs to the span of the two projected anchors on this plane, by the description on $X$. Its two coefficients are uniquely determined by $y$, and also by the independently general $z$. Hence they are constants, proving the first assertion. The second follows from (4) and $c^t L=K^*$.

By (4) and (5), $H(-)v$ factors via $c^t M$ through an isomorphism $D^\perp\to D$. Under its transpose the directions $q_i|_D$ correspond to $d_i|_{D^\perp}$, where $d_i$ is viewed as a functional on $K^*$.

Choose a basis $q_1,\ldots,q_4$ among the $q_i$, with dual basis $h_1,\ldots,h_4$. These four points on general $D$ are distinct, so their partners are distinct as well. Their cross ratios agree, for example

$$
\frac{[q_1q_2][q_3q_4]}{[q_1q_3][q_2q_4]}
                =\frac{[d_1d_2][d_3d_4]}{[d_1d_3][d_2d_4]},
$$

where the brackets are determinants on $D$ and $D^\perp$, respectively. Each left factor defines the irreducible Schubert divisor of planes meeting $\ker q_i\cap\ker q_j$, and each right factor the divisor of planes meeting $\langle d_i,d_j\rangle$. These are simple divisors, as is also seen in a graph chart at a plane with one-dimensional intersection. Different fixed two-planes give different divisors, since some plane meets one and is complementary to the other.

The left numerator has two distinct zeros and the denominator two distinct poles. They exhaust the available factors on the right. Permuting the cross ratio accounts for all three complementary pairings, hence all six distinct pair divisors. Thus each $d_i$ belongs to three distinct coordinate two-planes. Their nonzero intersection is a coordinate line. The resulting permutation of the $h_i$'s preserves each partition into complementary pairs, so is the identity or a double transposition. In the latter case $1_K-\sum_{i=1}^4d_iq_i$ has rank at least one on each of the two swapped blocks, whereas at most one term remains in (5). Therefore the permutation is the identity. A fifth term, if present, is a rank-one diagonal matrix and repeats one coordinate direction.

## 4. A primitive cubic relation

Absorb the nonzero scalars $d_i/h_i$ for the four basis directions into the $u_i$, writing the results as $\rho_i$. In the $h_i$ coordinates, (4) now gives

$$
H(M)v=\operatorname{diag}(\rho_1,\ldots,\rho_4)(c^tM)^t,\qquad
         \sum_{i=1}^4 \rho_i (h_i|_{D^\perp})^2=0.
$$

The second identity follows from $c^t X=D^\perp$ and $H(M)v\in D$. With $D^\perp=\langle y,\widetilde b\rangle$ and $\widetilde b$ a linear lift of $b$, the kernel of the four binary squares is generated by their signed three-column minors. The minor omitting $i$ is, up to sign, the product over the three pairs among the remaining indices of

$$
y(h_j)\widetilde b(h_k)-y(h_k)\widetilde b(h_j).
$$

The six linear factors are pairwise nonproportional for general $y$, since they are supported on different pairs of basis coordinates and vanish on $y$. Thus the four cubic minors have no common factor. Over the polynomial ring their primitive vector divides the relation vector, so the greatest common divisor of the four $\rho_i$ has degree $e-3$.

All poles with this same direction $v$ use the same test $c\otimes v$. Two independent ones would require six first reads on $L$ from at most five labels, as in §2. Hence $T$ and the four chosen basis directions can be fixed for that $v$. Each such $p^h$ divides all four $\rho_i$ by §2. Their total degree is at most $e-3$. Distinct $v$'s use disjoint sets of at least four active labels, hence at most $\lfloor38/4\rfloor=9$ directions occur. This proves (3).

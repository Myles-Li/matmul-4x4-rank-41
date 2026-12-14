# Coefficients and symmetric projections in the formal proof

Here the simultaneous kernel has dimension twelve. The dimension $f$ of the space $U_y$ of paired inputs is three or four, equal to the dimension of their paired rows. Contraction on a suitable $b_0$ identifies these two spaces. As in the [simultaneous construction](../core/universal-system.md), write $A_c$ for contraction by $c$ followed by the inverse of that identification. Thus $A_y=0$ and $A_{b_0}=1$. All dualities in this chapter are bilinear.

## The two equations on words

The first slot is $L=\ker a_i\cap\ker a_j$ for the two chosen labels. Write $D_M$ for the diagonal of first reads, $V$ for the second reads and $W$ for the output map. In the following equations vectors of reads have zeros inserted at $i,j$. This convention makes no difference after applying $D_M$ for $M\in L$.

A coefficient $s$ consists of a linear map $a\mapsto F(a,s)$ from $O$ to active words and a correction $H_s(a,M)$ bilinear on $O$ and the full first matrix space. Its legality requires


$$
W D_M F(a,s)=a\otimes R_s(M)+H_s(a,M)\qquad(M\in L).
$$


Here $R_s(M)$ is a row in $J$, determined by the equation. Put $H_s(c)(x,a)=H_s(a,x c)$, for $c\in K^*$. This must be symmetric in $x,a$. For fixed $c,x$, its trace in $a$ and the output column index must vanish, as a row in $J$. The trace condition fixes the part of the correction which could otherwise be moved into the first summand.

A tensor $T:K^*\to\{\text{legal coefficients}\}$ is compatible if $H_{T(c)}(d)=H_{T(d)}(c)$ and there exists an active word $w_T$ satisfying


$$
\begin{aligned}
 B_T(M)&=\sum_i e_i\otimes R_{T(e^i)}(M),\\
 D_M w_T&=V(B_T(M))+\sum_i F(Me_i,T(e^i))\qquad(M\in L).
 \end{aligned}
$$


The summation uses dual bases in $K,K^*$. In particular the second identity holds before applying the output map. These are `Legal`, `Compatible`, `blocks` and `Carries` in `TwvDatum`. For a linear family one can choose representatives linearly by lifting a basis.

## Two kernels at the radial point

If $H_s(y)=0$, the two rows at $xy,py$ determine the coefficient. Such coefficients are precisely the $s(u)$ for $u\in U_y$. There is a map $\psi$ with


$$
H_{s(u)}(c)=\psi(A_c u).
$$


Likewise the compatible tensors vanishing at $y$ are exactly $c\mapsto s(A_c u)$. The construction first subtracts the two lifts of a contracted paired input. The difference lies in the simultaneous kernel, hence is the word of a unique physical input in $\ker y\otimes J$. This is the decoding in `TwvFrame`. The resulting normalized identities and uniqueness are used in `TwvExact` and `TwvLayerRanks`.

For the next restriction define


$$
N=\ker\psi,\qquad
 G=\langle\psi(A_c u):u\in N,\ c\in K^*\rangle,\qquad
 P=\psi^{-1}(G),\qquad
 Z=\bigcap_c\ker(\psi A_c).
$$


In the source these are the kernel of `res`, then `live`, `piece` and `nullRows`. Write $k=\dim N,\ g=\dim G,\ z=\dim Z$. In particular $Z\subset N$, and $\dim P=k+g$. The symbols $g,z$ here are local to the construction.

Let $S$ consist of the legal $s$ for which $H_s(y)$ and $H_s(b_0)$ are in $G$. Let $\mathcal T$ consist of compatible tensors taking values in $S$. Two additional facts from the formal proof are important.

* Every $s\in S$ satisfies $H_s(c)\in G$ for **all** $c$. This is the assertion `Closed`. The proof in `TwvClosed` treats $P=U_y$, $G=0$ and the proper nonzero case separately. The last case requires the bounds on small kernels. Closure is not part of the definition of $S$.
* Evaluating the correction on $y$ maps $S$ onto $G$, and evaluating the tensor on $y$ maps $\mathcal T$ onto $S$. These are `slice_live` and `pool_onto` in `TwvPool`. In the latter lift one adjusts the value on $b_0$ by a tensor $c\mapsto s(A_c u)$, keeping the value at $y$ unchanged. Symmetry and closure then give membership on every slice.

The kernels are respectively the $s(u)$ and the tensors $c\mapsto s(A_c u)$ for $u\in P$. It follows that


$$
\dim S=k+2g,\qquad \dim\mathcal T=2k+3g.
$$


A functional $\lambda$ on $G$ defines a vector $\sigma_\lambda(s)\in K$ by $c(\sigma_\lambda(s))=\lambda(H_s(c))$. Its composition with $T$ is a symmetric map $K^*\to K$. The common kernel of the vectors on $S$ is $s(Z)$. The common kernel of the projections on $\mathcal T$ consists of the tensors with values in $s(Z)$. We call these tensors uncorrected. Every nonzero one has rank at least two, by `TwvPlainRank` and the exclusion of a paired input supported on one column line.

## The alternatives

One has $k\ge2$. If $G=0$, the small kernel exclusions force $k\ge3$ and `TwvStableThree` gives equality. There would be six uncorrected tensors on three rows. In `TwvNoStable` the column restrictions of these tensors and the lower bound of six on the dimension of the row readings violate the expansion bound on 38 active labels. This is the stable case in `TwvAlternatives`.

For $g>0$, $k+g\le f\le4$. The small kernel result `no_null` gives $z=0$ when $k=2$. When $k=3$ a single projection maps the five coefficients to a four-space, so $z\ge1$, and equality $z=3$ would give $G=0$. This gives the following exhaustive table from `TwvUnstable`.

| $k$ | $g$ | $z$ | $\dim S$ | $\dim\mathcal T$ | conclusion |
|---:|---:|---:|---:|---:|:---|
| 2 | 1 | 0 | 4 | 7 | [one faithful projection](seven.md) |
| 3 | 1 | 2 | 5 | 9 | [at least three uncorrected tensors](plain.md) |
| 2 | 2 | 0 | 6 | 10 | [two projections](double.md) |
| 3 | 1 | 1 | 5 | 9 | [one faithful projection](reflection.md) |

In the second row the scalar projection is supported on a three-space, which costs at most six symmetric dimensions. In the first and fourth rows $z\le1$ and the rank condition excludes any nonzero uncorrected tensor, so the projection is injective on the tensors. In the third row the two vectors together embed $S$ into $K\oplus K$. When $f=3$ only the first row is possible. When $f=4$ all four rows must be considered.

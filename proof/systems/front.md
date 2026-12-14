# From unrestricted multiplication to four paired rows

Consider the exact bilinear rank over $\mathbb C$ of four-by-four matrix multiplication. The purpose of this part is to reduce any hypothetical formula of length at most forty to the following data.

* The formula has exactly forty nonzero terms. Two independent **original** first coefficients span a pencil $S=\langle A,N\rangle\subset O^*\otimes K$ with full combined $O^*$-support, general rank at least three and no nonzero member of rank one.
* For $L=S^\perp\subset\operatorname{Hom}(K,O)$, only the other 38 terms are active. Their first, second and test evaluations $a,V,w$ give

$$
W D_M V(B)=MB,\qquad W=w^t,\qquad
              D_M=\operatorname{diag}(a(M)),\qquad M\in L .
$$

Here $B\in K\otimes J$ and $\dim O=\dim K=\dim J=4$.
* For general $y\in K^*$ choose a general basis $x,p$ of $\langle Ay,Ny\rangle^\perp$. Put $Y=\ker y$. The simultaneous kernel of $WD_{xy}$ and $WD_{py}$ is exactly $V(Y\otimes J)$, of dimension twelve. Both radial diagonals are invertible. The words $u$ with

$$
D_{xy}u=V(B_x),\qquad D_{py}u=V(B_p)
$$

form a four-space. The paired rows $(b B_x,b B_p)$, as $u$ and $b\in Y^*$ vary, span a four-space. Contraction by a fixed general $b$ is an isomorphism between these spaces. Every nonzero word has joint column span of $B_x,B_p$ of dimension at least two.

The proof of this reduction is independent of the subsequent five- and six-dimensional alternatives. The only imported multiplication rank inequality is the pinned $R(4,2,4)\ge26$ in [the source and evidence catalogue](../rectangles/sources.md). The geometric and algebraic arguments are over $\mathbb C$, with ordinary duality and no complex conjugation.

## 1. Selecting the flag and obtaining the list

Use [the active-length proof and its reading order](../pencil/README.md) through [the forty-term theorem](../pencil/forty.md). The final splitting argument there rules out every shorter formula, including a forty-term expression with a zero term. The choice of a slot and the exchange of the two outer factors preserve exact rank by the trace form. Thus we may now choose the two original labels in the orientation with full combined $O^*$-support. This is the orientation used below. Proofs allowing a pencil with an auxiliary generator are only used at the earlier stage indicated in that theorem.

Use the dimensions $(f,r,e,g,n)$ of [radial evaluations](../pencil/radial.md) §1. That note uses $R$ for the physical row space denoted by $J$ here. The correspondence with the words above is $u=D_{xy}^{-1}V(B_x)$. Diagonal commutation gives $x\otimes yB_p=p\otimes yB_x$, so both columns are supported in $Y$. Thus $f$ measures the word space, $r$ the first projection of the paired rows, and $e$ their total dimension. The number $n$ measures the simultaneous kernel. In the test formula, $g$ is the dimension of tests with columns in $\langle Ay,Ny\rangle$ whose evaluations remain test evaluations after multiplication by $D_{xy}^{-1}D_{py}$.

Apply [the short list](../pencil/profiles.md) §§1–2. Both orientations have $n\le15$. In particular [the column bound](../pencil/pure.md) §§1–2 excludes a joint column line for every nonzero paired input. The list in the full orientation is recorded below in the order used to apply the exclusions.

| $n$ | $f$ | $e$ | $g$ | allowed $r$ | tuples | treatment |
|---:|---:|---:|---:|:---|---:|:---|
| 12 | 2 | 2 | 0 | 1, 2 | 2 | [Small squares](small-square.md) |
| 12 | 3 | 3 | 1 | 1, 2, 3 | 3 | [Small squares](small-square.md) |
| 12 | 5 | 5 | 3 | 3 | 1 | [Five paired rows](../rectangles/profile.md) |
| 13 | 4 | 3 | 2 | 2, 3 | 2 | [One extra word](../extensions/case13.md) |
| 13 | 5 | 4 | 3 | 2, 3, 4 | 3 | [One extra word](../extensions/case13.md) |
| 14 | 6 | 4 | 4 | 3 | 1 | [Two extra words](../extensions/case18.md) |
| 12 | 4 | 4 | 2 | 2, 3, 4 | 3 | [The radial kernel](../planes/radial-kernel.md) |

The table lists necessary conditions. It makes no existence claim about any of these tuples. The counts use tuple values only. The title of a case or the number in a filename plays no role in the enumeration.

## 2. The exclusions and their hypotheses

For $n=12$, [the general-plane argument](../pencil/planes38.md) §5 gives the nonzero determinant when $f=e\le4$. Also $V(Y\otimes J)$ is always in the simultaneous kernel by the formula for $M=xy,py$, and $V$ is injective. Equality follows from dimension twelve. This proves the radial identification used for both small sizes and size four.

* **Sizes two and three.** Use [the small-square proof](small-square.md). It uses only §§1–3 of [the simultaneous system](../core/universal-system.md), whose construction uses invertibility of the general contraction and has no numerical dependence on its square size. The kernel formula at a general flag is [radial evaluation](../planes/radial-kernel.md) §1. For these two sizes the small-square proof supplies its own dimension count, using [the zero-correction argument](zero-rows.md) and [the seven-space obstruction](seven.md). The latter uses [the local row calculation](../core/socle-rows.md) with the [physical row inequality](../pencil/rows.md) for the original anchors. In particular these two exclusions do not assume the degree or classification of the size-four system.
* **Size five at $n=12$.** The parameters are exactly (2) in [five paired rows](../rectangles/profile.md). Its proof includes the two alternatives in [independent rows](../rectangles/independent.md) and [proportional rows](../rectangles/proportional.md). It does not use the determinant assertion at size five.
* **Dimension thirteen.** Both rows here have $f=e+1$ with $e=3,4$. [The physical multiplier exclusion](../extensions/physical-extra.md) applies on the general plane, and [the one-extra-word proof](../extensions/case13.md) removes the remaining case for both sizes, using [the pole estimate](../extensions/row-poles.md). The estimates for a fixed support line, including the additional restriction on the opposite support at equality, are proved in [the inner-three rectangle](../pencil/rectangle32.md) §6. They concern the original forty terms.
* **Dimension fourteen.** The general paired rows have dimension four and their general radial projection has dimension three. The absence of pairs on a single column was established before the case split. The [two-operator proof](../extensions/quotient14.md) derives the quotient normalization and independence on the 38 labels. Use the preliminary complementarity calculation of [the fourteen-dimensional proof](../extensions/case18.md) §1 before the operator proof and then §§2–8 for the exclusions. The alternatives refer only to those preliminary identities, the common-kernel calculation, and the rank and derivative tests of the same proof.

This leaves the last row of the table. Its three choices of $r$ all satisfy the hypotheses in the opening statement. In particular no further assumption on that projection dimension is needed to begin [the size-four construction](../core/universal-system.md).

## 3. Finite checks

The [active-length script](../pencil/verify.py) enumerates the integer bounds before and after passage to 38 labels, then tests the exact set of fifteen tuples. The [five-row script](../rectangles/verify.py) checks the additional arithmetic in that branch and the pinned record for the imported rectangular theorem. These offline scripts check finite arithmetic, reference consistency and evidence records only.

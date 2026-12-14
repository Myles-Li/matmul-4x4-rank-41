# The last three four-row profiles

**Theorem.** In an exact forty-term formula over the complex numbers take an eligible pencil of two original first coefficients with full combined image. In the notation of [the numerical list](../pencil/profiles.md), the tuple

$$
(n,f,e)=(12,4,4)
$$

is impossible for every ordinary row dimension $r$.

**Proof.** Exactly 38 labels are active by [the active-length theorem](../pencil/forty.md). The contraction on the four-dimensional paired space has a nonzero determinant by [the general-plane test](../pencil/planes38.md). Thus [the simultaneous system](universal-system.md), [the two-projection reduction](two-projections.md) and [the six-dimensional exclusion](exclude-six.md) give

$$
\mathcal S=K\oplus\mathbb C\eta,\qquad
 \mathcal T=\{(C,L(C)):C\in Q^\perp\subset\operatorname{Sym}^2 K\},
$$

where $Q\ne0$ and the extra column $L(C)$ is linear. A pure point is a line $[z]$ with $Q(z^2)=0$ and $L(z^2)=\alpha z$. Its tensor is $z\otimes s_z$ with $s_z=(z,\alpha)$. By [the two-point theorem](../extensions/two-pure.md) there are at least two distinct pure points.

For any one of them, on $L_z=\{M\in L:Mz=0\}$ the first word identity becomes

$$
D_M\pi(z\otimes s_z)=V(z\otimes R_{s_z}(M)).
$$

The row image $R_{s_z}(L_z)$ has dimension at most one by [the local row lemma](socle-rows.md) applied over the residue field itself. Equivalently, if this dimension were $p\ge2$, the first reads of all labels seeing the corresponding $p$ physical rows would have rank at most $p$ on $L_z$, contrary to [the physical row inequality](../pencil/rows.md).

A one-dimensional row image is impossible by [the product-test argument](dead-coordinates.md). Thus all pure points have zero row image. But [the two zero-row calculation](../extensions/zero-pair.md) shows there is at most one such point. This contradiction proves the theorem. $\square$

The order of the last three steps matters. The degree calculation forces two points without making an assumption on their types. The product-test argument is local at a single point and applies even if many other pure points exist. Only the last calculation compares two zero-row points.

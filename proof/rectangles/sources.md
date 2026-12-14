# Sources, hypotheses and scope of the checks

## Imported result

The numerical input to the [rectangular appendix](rectangle-bounds.md) is the lower bound $26\le R(4,2,4)$ for the full rectangular tensor over $\mathbb C$. We use the theorem for all fields at the pinned revision of the **Justus42/matmul-rank-n2m** project. See the [project's authorship and AI contribution notes](https://github.com/Justus42/matmul-rank-n2m/blob/a1e0deb6d5ef38032d64c5b3813ec7a96a49ace0/README.md#how-this-project-works), the [definitions of bilinear algorithm and rank](https://github.com/Justus42/matmul-rank-n2m/blob/a1e0deb6d5ef38032d64c5b3813ec7a96a49ace0/lean/MatMulRank/Definitions.lean#L41-L54), and [the theorem on the lower bound](https://github.com/Justus42/matmul-rank-n2m/blob/a1e0deb6d5ef38032d64c5b3813ec7a96a49ace0/lean/MatMulRank/Solution.lean#L78-L84).

The required inference uses only exact bilinear formulas over a field. Enumerating $t$ terms by $\mathrm{Fin}(t)$ gives the two linear inputs, the output matrices and the universal correctness identity in the external definition. The infimum defining rank is at most this $t$. The lower bound consequently applies after any of our linear substitutions that leave precisely the unrestricted rectangular product, including formulas with zero terms. In the appendix this input is used in the rank-one normal case of §4, the first step of §4.1, and the plane support bound of §5.

## Method and related work

The tangent quotient method adapts the use of commuting diagonal evaluations and alternating directions in [Jason Yang, arXiv:2609.14393v3, especially §§3–4](https://arxiv.org/pdf/2609.14393v3). For the rectangular inputs of sizes $2\times2$ and $3\times2$, see also [Alekseev and Smirnov](https://doi.org/10.4213/spm47) and [Yang's preprint](https://arxiv.org/abs/2609.14393v3). The appendix gives the needed arguments directly. No priority claim is intended.

The proof uses standard linear algebra, unique factorization, elementary projective geometry, and the characteristic-zero fact that the general rank of the differential of a morphism on a smooth irreducible variety is the dimension of the image. This last fact is used in the proof of the full four-by-three bound in the appendix. Equivalently one may choose a transcendence basis in the image field, use separability to compute the dimension of the span of its differentials in the source field, then take a general open set where the corresponding Jacobian minors have that rank.

## Conditions supplied by the surrounding argument

* An exact forty-term complex formula with no zero term. No assertion here concerns border rank.
* Two labels of the original first slot whose two-dimensional span has no nonzero rank-one matrix, contains a matrix of rank at least three, and has total column dimension four. The two labels need not span the pencil in any prescribed basis.
* A general radial incidence with those two labels inactive and the other 38 active. The general row and kernel dimensions are exactly the four quantities in (2) of the [main proof](profile.md).

Those are the only hypotheses imported from a surrounding reduction. How to choose a pencil in an arbitrary formula and how to obtain a list of possible profiles are separate questions. The proof includes its own derivation of the output row plane, the exclusions for a moving pure column, the two first-reading ranks, and the counts in both final cases.

## Evidence and reproducibility

The [replay extract](rank26-evidence.json) gives the revision, theorem, source module digests and outcomes of two earlier successful Lean runs on the imported theorem. The first used Lean 4.36.0. The second used Lean 4.33.1 with a different mathlib revision. The reported axioms in both cases were classical choice, propositional extensionality and quotient soundness. For comparison with a checkout, module names give the paths under the project's Lean source directory, with dots changed to slashes and the suffix `.lean` added. The digests refer to the source bytes used for those checks.

The [local script](verify.py) checks the internal consistency of this extract, the local links, and the small integer cases in the proof. It can also compare the source digests against a supplied source directory. It does not fetch anything or run Lean. In particular the arguments excluding the profile are mathematical proofs to be checked by the reader. The two earlier runs recorded in this extract concern only the imported rectangular inequality. The [formal proof](../formal/overview.md) uses the same rectangular sources in a separate verification of the lower bound 41.

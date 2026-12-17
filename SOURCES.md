# Sources and scope

This collection presents a [formal lower bound](lean/Lower41.lean), a [guide to its proof](proof/formal/README.md), a separate geometric argument and a review of earlier approaches. The following references distinguish inputs to the proof from comparisons used in the historical chapters.

## The question and the control formulas

* The [LeftToSolve problem](https://lefttosolve.com/p/aist-rank-4x4-matrix-multiplication-char0) asks for a rational formula with at most 47 products. The [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/89c5895805a2fd62d4f24998e56a8c13eeaf3daa/statements/aist-rank-4x4-matrix-multiplication-char0.lean) credits @eltociear. The lower-bound question uses the same definition at smaller lengths.
* [AlphaEvolve](https://arxiv.org/abs/2506.13131) and [Dumas, Pernet and Sedoglavic](https://arxiv.org/abs/2506.13242) provide the complex and rational 48-product reference points. The historical chapters use the rational construction in several different coordinate systems.
* [Fawzi et al., AlphaTensor](https://doi.org/10.1038/s41586-022-05172-4) give the characteristic-two comparison. [A. V. Smirnov](https://arxiv.org/abs/1412.1687) gives the approximate 46-product family. Both are relevant to the limitations of searches for exact rational formulas.

## Inputs to the lower bound

* The method of alternating directions in a tangent quotient draws on [Jason Yang, version 3](https://arxiv.org/abs/2609.14393v3). See also [Alekseev and Smirnov](https://doi.org/10.4213/spm47) for the rectangular setting.
* The external numerical result used in the manuscript is a lower bound of 26 for the four-by-two by two-by-four product. Credit belongs to the [Justus42/matmul-rank-n2m project and contributors](https://github.com/Justus42/matmul-rank-n2m/tree/a1e0deb6d5ef38032d64c5b3813ec7a96a49ace0). The [exact definitions, theorem and replay notes](proof/rectangles/sources.md) identify the version and explain how its inputs match the current definitions. The upstream library remains a separate dependency.
* The [main statement](proof/theorem.md) identifies the standard geometric background. References in individual sections indicate the order in which intermediate results are used.

## Related investigations

* The [Cloudroom Math campaign](https://github.com/matyasstoch/cloudroom-math/tree/c1afe73b1f6dc3175c702c72a7dffe36a9588ddb) includes earlier rank-sum equality arguments, local obstructions and example formulas. Related comparisons include [Agarwal on local replacement](https://arxiv.org/abs/2609.13596) and [Tomar on binary local optimality](https://www.mefyi.com/papers/rank-47-local-optimality/). Local results refer to particular formulas, fields and allowed modifications.
* [iKzN's proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/267261) concerns the fixed-input-forms test. [A separate proposal by zxcipo753](https://github.com/lefttosolve2/open-math-agents/pull/284872) relates the coefficient equations to a scaled integral decomposition of the trace of a triple product. Neither reduction supplies the 47 products or enters the proof of the lower bound.
* [Zhiyang Chen's search for four-by-four schemes](https://zenodo.org/records/24404332) reports additional 48-product constructions and exclusions restricted to specific searches. The [lower bound of 39 by Wu and Peng](https://hexagonmath.org/2612.00461v1) applies over the two-element field and, by reduction, to rational formulas with odd denominators. The rational formulas considered here allow arbitrary denominators.
* The [weight appendix](history/weights.md) identifies references for tangent spaces of matrices of bounded rank, connected tensor estimates, cycle equations and the Jordan decomposition argument.

Third-party coefficient archives, preprints and upstream library sources are not bundled here. The original authors retain credit for those works. No claim of novelty or independent peer review is made.

## Coefficient equations and reconstruction

The matrix-unit formulation follows [the R1 reduction by pix3l-p33p3r](https://github.com/lefttosolve2/open-math-agents/pull/166429). The merged proof of its first step, the expansion of a matrix product in coordinates, is [wqty123's submission](https://github.com/lefttosolve2/open-math-agents/pull/203323). [jhkchan](https://github.com/lefttosolve2/open-math-agents/pull/194131) also submitted a proof of this step. The second step asks for the 47 products themselves. The [coefficient-equation module](lean/ProductCoordinates.lean) proves the equivalence directly by expanding the two matrix arguments. Its Lean proof uses the statement definition and the linear-read identities in this collection.

## Coefficient tables and historical checks

The [licensing guide](LICENSING.md) distinguishes the project's original work from these sources. The archive contains original checks and summaries. External coefficients and their transcriptions are separate inputs.

* **Rational controls.** Comparisons used the Dumas, Pernet and Sedoglavic [rational tables](https://github.com/jgdumas/plinopt/tree/510e8f34676108530798a4a862a8e7a537343981/data) and a separate [PLinOpt set credited to Ruchit Patel](https://github.com/jgdumas/plinopt/blob/d327daa9454dbfb103cd9de816c9d9cca3808442/data/4x4x4_48_202_L.sms). The triples use the suffixes `L`, `R` and `P` with stems `4x4x4_48_rational` and `4x4x4_48_202`. Both use 48 products. The two snapshots include the [PLinOpt license text](https://github.com/jgdumas/plinopt/blob/d327daa9454dbfb103cd9de816c9d9cca3808442/Licence_CeCILL-B_V1-en.txt). Consult the upstream terms for each input.
* **Other controls.** The [Cloudroom collection and its credits](https://github.com/matyasstoch/cloudroom-math/tree/c1afe73b1f6dc3175c702c72a7dffe36a9588ddb), the [AlphaEvolve coefficient mirror](https://github.com/asmeurer/alphaevolve-matrix-decompositions/blob/main/444_decomposition.py), [Tomar's binary comparisons, Table 6](https://hexagonmath.org/pdf/2611.00375v2#page=22) and the [Lille matrix multiplication catalogue](https://fmm.univ-lille.fr/) are external resources. Their code, datasets and any separately credited components keep their own terms.
* **Reconstruction.** The three-by-three residual-minor approach in [hristovassilev's contribution](https://github.com/lefttosolve2/open-math-agents/pull/176009) informed the investigation of recovery from partial data. The [four-by-four reconstruction](history/reconstruction.md) and [operator arguments](history/operators.md) develop the project's own tests. The [example checker](history/verify_recovery.py) builds its small examples locally.
* **Smirnov support check.** [Section 99.4](history/restrictions.md#4-preserving-the-zero-positions-of-an-approximate-formula) presents an eight-block certificate computed from the supports of [Smirnov's printed table, pages 2–7](https://arxiv.org/pdf/1412.1687). Box numbers refer to the original ordering. The optional `--table` check uses a reader-supplied transcription of 2,208 coefficients. The table and source PDF remain external. The project's grants cover its own analysis and implementation only.

# Four-by-four matrix multiplication

[简体中文](README.zh.md) | **English**

**A lower bound of 41 for exact bilinear rank**  
Research draft for independent review · December 2026

## A note from the author

I am not a mathematics major. My interest in this project began with a question about the exact bilinear complexity of matrix multiplication. Two four-by-four matrices can be multiplied over the rationals using 48 products of linear forms. Can this number be reduced to 47?

Each improvement in the lower bound narrows the range of possible answers. What I am less sure of is how much these improvements tell us about the question that interests me most. If 48 is optimal, what makes the forty-eighth product indispensable?

As a student, I have limited funds and computing resources. I have therefore decided to share the results of this investigation at its present stage.

The original question remains open. Alongside the proposed lower bound, I have included the approaches that yielded partial results and those that encountered obstructions. I hope this account of what each method establishes, and where it stops, will be of use to others working on the problem.

## Abstract

Every exact bilinear formula for multiplying two four-by-four matrices over the complex numbers requires at least 41 products of linear forms. The same bound holds over the rationals. The proof restricts an assumed forty-term formula to the common kernel of two first reads. Comparing rank-one inputs on this kernel gives a system of linear maps on the 38 remaining labels.

The last three numerical profiles lead to a common obstruction. In the formal proof a comparison with the reflected formula singles out a hyperplane. Six tensors on it give commuting operators on a space of dimension seven. The resulting bound on physical inputs conflicts with the equations for two independent words.

## Relation to the Lean proof

> *I need someone to Lean on*

The [formal theorem](lean/Lower41.lean) covers arbitrary complex and rational linear reads and the exact rational coefficient equation in the catalogue. The [guide to the formal proof](proof/formal/README.md) explains the reductions and the final contradiction. The [geometric manuscript](proof/README.md) uses a finite scheme and a separate degree calculation on a curve. Its distinctive steps remain subject to independent review. See the [comparison](lean/Arguments.md).

The [48-product construction of Dumas, Pernet and Sedoglavic](https://arxiv.org/abs/2506.13242) supplies the upper bound. The manuscript leaves open both the attainability of 41 and the [original question of 47 rational products](https://lefttosolve.com/p/aist-rank-4x4-matrix-multiplication-char0). It makes no claim about border rank or priority.

## Reading the manuscript

* [PDF with bookmarks and references](rank-41.pdf) · [Formal proof guide](proof/formal/README.md) · [Geometric manuscript](proof/README.md) · [34 historical routes and supplementary studies](history/README.md)
* [Statement and proof outline](proof/theorem.md) · [Notation and the two case counts](proof/guide.md)
* [Reduction to fifteen numerical possibilities](proof/systems/front.md) · [The common system for the last three cases](proof/core/universal-system.md)
* [Two possible dimensions](proof/core/two-projections.md) · [Dimension five](proof/core/exclude-five.md) · [Dimension six](proof/core/exclude-six.md)
* [How the different counts fit together](history/lessons.md) · [Nine inputs with four active terms](history/nine.md) · [Signed determinants and diagonal weights](history/weights.md)
* [Exact recovery from incomplete data](history/reconstruction.md) · [Recovering multiplication from planes and operators](history/operators.md)
* [Rational dictionaries and field dependence](history/dictionaries.md) · [Zero products and square-zero inputs](history/tests-exact.md) · [Other restrictions and a support certificate](history/restrictions.md)

The original list of 18 cases and the shorter list of 15 concern the same question about **40** products. Eight earlier cases are excluded sooner, while five smaller cases are treated later. The 34 historical approaches span a wider investigation. Their outcomes range from exact tests to unsuccessful constructions and open questions.

## Checking the result

* [Lean sources and rebuild instructions](lean/README.md) · [Unfolded statements and axiom checks](lean/Rank41Audit.lean) · [Main theorem](lean/Lower41.lean) · [Verification record](lean/verification.json)
* [Sources and attribution](SOURCES.md). The [rectangular input](proof/rectangles/sources.md) and the [record of its two Lean replays](proof/rectangles/rank26-evidence.json) concern the external bound of 26 for a different multiplication tensor.
* Run `python -B -X utf8 verify.py` with Python 3.11 or later in this directory. The offline checks compare the Lean source hashes and twelve axiom reports with the saved record. They also cover local references, case counts, degree and support estimates, the exterior determinant in Section 81, the weight appendix and selected reconstruction examples. The script uses only the standard library. It does not run Lean or validate the geometric arguments.

## Contributions

The author directed the investigation, including the decision to revisit a rational obstruction over the complex numbers. OpenAI's Codex and other OpenAI models contributed to the mathematical arguments, computations, Lean formalization and English manuscript.

## Licenses and citation

The project's original programs and Lean proof sources use the [MIT License](LICENSE). Original manuscript text, documentation, figures and tables use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party material retains its own terms, including the catalogue inputs, external libraries and coefficient data. See [scope, exceptions and suggested credit](LICENSING.md) and [sources](SOURCES.md).

# Geometric manuscript

These 72 sections present the geometric argument for independent review. The [guide to the formal proof](formal/README.md) describes the alternative proof checked in Lean, with direct references to its source modules.

Begin with [the claim and argument](theorem.md) and [notation](guide.md). Each chapter below contains its own statements and proofs. The chapter order groups related ideas. Where arguments share one lemma the links indicate which part to use first.

## 1. Orientation

1. [An exact rank lower bound for four-by-four matrix multiplication](theorem.md)
2. [Reading guide and notation](guide.md)
3. [From unrestricted multiplication to four paired rows](systems/front.md)

## 2. Rectangles and pencils

4. [Sources, hypotheses and scope of the checks](rectangles/sources.md)
5. [Rectangular bounds and support estimates](rectangles/rectangle-bounds.md)
6. [Selecting a pencil in a forty-term formula](pencil/selection.md)
7. [The inner-three rectangle and two line bounds](pencil/rectangle32.md)
8. [Radial evaluations, tangent spaces and the two kernels](pencil/radial.md)
9. [Column-preserving input pairs](pencil/pure.md)
10. [Two independent multipliers on a moving plane](pencil/planes.md)
11. [A simultaneous test on four first inputs](pencil/four-slices.md)
12. [Forty terms are necessary, and every eligible pencil has 38 active labels](pencil/forty.md)

## 3. Thirty-eight active labels

13. [A physical row inequality at an arbitrary point](pencil/rows.md)
14. [Linear families of intrinsic words cannot occur](pencil/linear-family.md)
15. [General planes at twelve simultaneous dimensions](pencil/planes38.md)
16. [Large row graphs in a table with 38 active labels](pencil/graphs.md)
17. [Two physical multipliers on a moving plane](pencil/intrinsic.md)
18. [Bounding the test space by a binary determinant](pencil/test-pairs.md)
19. [Comparing two radial parameters](pencil/parameters.md)
20. [The remaining cubic at simultaneous dimension sixteen](pencil/cubic.md)
21. [From 38 active labels to fifteen numerical cases](pencil/profiles.md)

## 4. Zero, one or two additional dimensions

22. [Five paired rows at a twelve-dimensional simultaneous kernel](rectangles/profile.md)
23. [Independent rows](rectangles/independent.md)
24. [Proportional rows](rectangles/proportional.md)
25. [A physical multiplier is impossible when $f=e+1$](extensions/physical-extra.md)
26. [Controlling the denominator of a complementary minor](extensions/row-poles.md)
27. [One extra simultaneous word and $f=e+1$](extensions/case13.md)
28. [The two quotient operators at fourteen simultaneous dimensions](extensions/quotient14.md)
29. [Two moving multiplier directions at simultaneous dimension fourteen](extensions/case18.md)
30. [A single common output is impossible in the last fourteen-dimensional case](core/one14.md)
31. [The corrected operator cannot have generic rank one at a plane normal](core/normal14.md)
32. [Moving image planes without a common line at simultaneous dimension fourteen](core/alternating14.md)
33. [The common image line at fourteen simultaneous dimensions](extensions/common14.md)

## 5. A simultaneous system

34. [Choosing disjoint pivots](quadrics/disjoint.md)
35. [The kernel of radial evaluation](planes/radial-kernel.md)
36. [A simultaneous system without a bound on the word span](core/universal-system.md)
37. [Words without the symmetric correction](systems/zero-rows.md)
38. [A local row module is killed by the maximal ideal](core/socle-rows.md)
39. [A seven-dimensional symmetric system](systems/seven.md)
40. [The two small square sizes at twelve simultaneous dimensions](systems/small-square.md)
41. [The quartic of planes through a general point](planes/point-plane.md)
42. [Three tensors cannot use two rows with zero square correction](planes/three-two.md)
43. [Reduction to at most two symmetric projections](core/two-projections.md)

## 6. The two symmetric projections

44. [Exclusion of the six-dimensional coefficient space](core/exclude-six.md)
45. [No complete fiber of pure tensors over one inner line](core/vertical-fiber.md)
46. [The twelve pure tensors of the two-component system](core/twelve.md)
47. [The curve of symmetric tensors over the projection line](extensions/projection-curve.md)
48. [A seven-space when the two defining equations drop rank](extensions/horizontal.md)
49. [A two-dimensional family on every plane in a fixed hyperplane](core/two-words.md)

## 7. The single symmetric projection

50. [The last three four-row profiles](core/exclude-five.md)
51. [The five-row correction cannot be small on a hyperplane](planes/hyperplane-correction.md)
52. [A pure point with a nonzero row needs at least seven labels](quadrics/core-cut.md)
53. [A nine-dimensional space with full support in four by three costs at least 27](quadrics/nine27.md)
54. [Three-dimensional test columns on a rank-one family](planes/three-test-columns.md)
55. [Eliminating the nonzero row by product tests](core/dead-coordinates.md)
56. [Two zero-row pure points are impossible](extensions/zero-pair.md)

## 8. Geometry of the plane curve

57. [Two injective multipliers on a moving plane](planes/two-tangents.md)
58. [The exceptional inner line and the rank of a supported lift](core/exceptional-line.md)
59. [Fixed directions above an exceptional hyperplane](core/exceptional-fixed.md)
60. [Visible directions in the first variation at an exceptional point](extensions/local-jets.md)
61. [Three or four physical rows on a horizontal component](planes/point-rows.md)
62. [The tangent family of a pure point in the five-row system](planes/pure-tangent.md)
63. [A five-row shortcut for three groups of four](systems/quartets.md)
64. [Counting the ordinary polar contributions](planes/point-count.md)

## 9. Squares and final degree count

65. [Minimum support of a two-by-two corner](planes/corner-support.md)
66. [Each radial input in a disjoint pair needs twelve output directions](quadrics/radial12.md)
67. [Divisors where the supported squares are deficient](quadrics/square-divisor.md)
68. [A Schubert component when the simultaneous coefficient space has dimension five](quadrics/schubert5.md)
69. [The rank-two relation on a Schubert component](quadrics/schubert-pair.md)
70. [The rank-three relation on a Schubert component](quadrics/schubert-three.md)
71. [A conic of special normals cannot carry a degree-three word at $s=5$](quadrics/normal-conic.md)
72. [At least two pure points in the five-dimensional system](extensions/two-pure.md)

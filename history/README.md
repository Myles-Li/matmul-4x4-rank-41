# Research history and further studies

These chapters accompany the [geometric manuscript](../proof/README.md) and the [formal proof](../proof/formal/README.md). The first seven retain all 34 historical route numbers. The next chapter compares the classifications and explains the weight calculation. The supplementary studies give detailed arguments, including the recovery of full formulas from partial data. The summaries preserve the hypotheses and limits of the recorded results. They do not certify every calculation in the research archive.

## History of the problem

73. [From known formulas to a smaller problem](starting.md)

    * [1. Lifting a binary formula](starting.md#1-lifting-a-binary-formula)
    * [2. Editing the rational 48-product formula](starting.md#2-editing-the-rational-48-product-formula)
    * [3. Designing a formula by its support](starting.md#3-designing-a-formula-by-its-support)
    * [4. Freezing a core](starting.md#4-freezing-a-core)
    * [5. Varying the core along a curve](starting.md#5-varying-the-core-along-a-curve)

74. [From symmetry to recovery of all outputs](recovery.md)

    * [6. Symmetries and orbits](recovery.md#6-symmetries-and-orbits)
    * [7. Separating scalar and traceless parts](recovery.md#7-separating-scalar-and-traceless-parts)
    * [8. Choosing only 31 products first](recovery.md#8-choosing-only-31-products-first)
    * [9. Restricting an input and eliminating labels](recovery.md#9-restricting-an-input-and-eliminating-labels)
    * [10. Adding a coordinate to recover commuting operators](recovery.md#10-adding-a-coordinate-to-recover-commuting-operators)

75. [Rank sums, restrictions and moving inputs](counts.md)

    * [11. Rank sums and equality](counts.md#11-rank-sums-and-equality)
    * [12. Coordinates for completion](counts.md#12-coordinates-for-completion)
    * [13. Poles at three](counts.md#13-poles-at-three)
    * [14. Rectangular multiplication](counts.md#14-rectangular-multiplication)
    * [15. Moving the rank-one input](counts.md#15-moving-the-rank-one-input)
    * [16. Counting simultaneous disappearances](counts.md#16-counting-simultaneous-disappearances)

76. [What several tests can recover together](matching.md)

    * [17. Moving between exact formulas](matching.md#17-moving-between-exact-formulas)
    * [18. Correcting approximate multiplication](matching.md#18-correcting-approximate-multiplication)
    * [19. Coordinating three sets of 31 anchors](matching.md#19-coordinating-three-sets-of-31-anchors)
    * [20. Twenty-five prescribed slices](matching.md#20-twenty-five-prescribed-slices)
    * [21. Two skew ranks and a counterexample](matching.md#21-two-skew-ranks-and-a-counterexample)

77. [Sparse inputs, derivatives and arithmetic](tests.md)

    * [22. Four active terms at an input](tests.md#22-four-active-terms-at-an-input)
    * [23. Differentiating coordinatewise products](tests.md#23-differentiating-coordinatewise-products)
    * [24. Denominators of arbitrary depth](tests.md#24-denominators-of-arbitrary-depth)
    * [25. A common cubic for three slots](tests.md#25-a-common-cubic-for-three-slots)
    * [26. A degree-48 auxiliary polynomial](tests.md#26-a-degree-48-auxiliary-polynomial)

78. [Three-slot constraints and the case of full recovery](three.md)

    * [27. Three zero products](three.md#27-three-zero-products)
    * [28. Inserting a traceless matrix](three.md#28-inserting-a-traceless-matrix)
    * [29. The deficiency after three inputs](three.md#29-the-deficiency-after-three-inputs)

79. [Algebra encodings and cyclic compatibility](cycles.md)

    * [30. Encoding one multiplication in an algebra](cycles.md#30-encoding-one-multiplication-in-an-algebra)
    * [31. Transport around three edges](cycles.md#31-transport-around-three-edges)
    * [32. The same multiplier in all three slots](cycles.md#32-the-same-multiplier-in-all-three-slots)
    * [33. Recovering labels from three rank-one tests](cycles.md#33-recovering-labels-from-three-rank-one-tests)
    * [34. Exterior products and missing anchors](cycles.md#34-exterior-products-and-missing-anchors)

80. [Comparing the counts and the evidence](lessons.md)

## Supplementary studies

81. [Nine inputs with four active terms](nine.md)

82. [Signed determinants and generic diagonal weights](weights.md)

83. [Exact recovery from incomplete data](reconstruction.md)

84. [Recovering multiplication from planes and operators](operators.md)

## Further historical results

The [formal proof guide](../proof/formal/README.md) occupies Sections 85–96. The following three chapters resume the historical studies, with their own review boundaries.

97. [What the same list of products can recover](dictionaries.md)

98. [Two more exact tests for rational multiplication](tests-exact.md)

99. [Additional restrictions on the form of a formula](restrictions.md)

## Checking the examples

The [nine-input check](verify_nine.py) reconstructs the normal form in Section 81.5, computes the indicated exterior minor at all 133 interpolation points and checks the eight slice planes, including their intersections. The earlier classification leading to this normal form is outside this check.

The [recovery checks](verify_recovery.py) verify the two small cubic ranks, the interpolation identity, six discriminants, the zero-product and constant-product ranks and the target entries of the eight blocks. The ranks use minors modulo 101 for lower bounds and the constructions in the text for upper bounds. The script accepts an optional `--table` argument for a UTF-8 text extraction of pages 2–7 of Smirnov's paper, with the printed term headings and four rows of twelve entries per term. That option compares the 24 singleton and 112 empty positions to the supplied transcription. The script does not reproduce the other historical computations or the proofs of the equivalences.

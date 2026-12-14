# From symmetry to recovery of all outputs

## 6. Symmetries and orbits

A cyclic permutation of the slots preserves $\operatorname{tr}(XYZ)$. Reversing the order and transposing the matrices gives another symmetry. Searching by orbits requires choosing representatives, stabilizers and orbit sizes that add up to the budget. Fixed labels and pairs under sign changes provide smaller systems. A successful orbit construction gives a formula after expansion. Failure of a chosen orbit pattern is limited to formulas with that action. Perturbations can break the action.

A question about the odd lengths of familiar formulas led to a fixed-point test. If a finite group of order a power of two preserves an odd multiset of nonzero simple tensors, some tensor must be fixed by the entire group. Every orbit of size greater than one has even size, and multiplicities are constant along each orbit. This observation, also used in the [Cloudroom analysis](https://github.com/matyasstoch/cloudroom-math/tree/c1afe73b1f6dc3175c702c72a7dffe36a9588ddb), applies to the chosen symmetry group. It does not force the optimal rank to be odd.

## 7. Separating scalar and traceless parts

An exact 46-term rational identity was obtained for $\operatorname{tr}(XYZ)$ when **all three** matrices are traceless. Allowing an arbitrary third input demands the scalar output as well. In dimension four use

$$
X=X_0+\tfrac14\operatorname{tr}(X)I .
$$

Expanding the three slots shows exactly which terms containing one or more traces are missing. Permitting changes to the extensions of the linear forms by multiples of the trace is stronger than keeping the forms fixed. The restrictions studied so far do not yield an unrestricted 47-term formula. A separate near-example computes the product modulo the scalar matrices. It misses a full output direction despite passing several tests on restricted inputs.

## 8. Choosing only 31 products first

Regard a product of two linear forms as a rank-one $16\times16$ matrix. Let $S$ be the sixteen-dimensional space of scalar outputs $(X,Y)\mapsto\operatorname{tr}(CXY)$. If an independent set of 47 products spans $E\supset S$, its images in the quotient by $S$ span exactly 31 dimensions. Choose 31 independent images and let $A$ be the span of their representatives. Then $A\cap S=0$ and $E=A\oplus S$.

Conversely, given such an $A$, it suffices to find rank-one points of $A+S$ whose projections onto $S$ span all of $S$. Choose sixteen with independent projections. These and the original 31 represent every output. A shorter independent formula can be padded to 47 independent products by adjoining matrix units outside its span, with zero output weights. This argument explains the number 31 and the need for a simultaneous spanning test.

## 9. Restricting an input and eliminating labels

If the remaining first inputs lie in a subspace $D$, every first form annihilating $D$ drops out. Free directions in a second input can remove further terms when they allow independent corrections without changing the required product. The central issue is whether the same chosen directions work for both operations.

An earlier manuscript reported a bound of 25 for an arbitrary eight-dimensional first-input space acting on four columns. Its rank-one-normal argument required a repair when all induced functionals vanish. A revised grouping argument for 25 is a separate research claim. The general eight-dimensional entry of the small table in the [rectangular chapter](../proof/rectangles/rectangle-bounds.md) is 22. The [additional estimates](../proof/pencil/rows.md) in §1 give 24 after dimension-preserving reduction. The lower bound of 41 does not require the general claim of 25.

## 10. Adding a coordinate to recover commuting operators

Compress a simultaneous diagonal model by one coordinate. Relative to the decomposition into the retained space and a line, the top-left block of a commutator of two commuting extensions gives

$$
[A_x,A_y]=u_y v_x^{t}-u_x v_y^{t}.
$$

The right side has rank at most two. A family of such identities is useful only when the same vectors and covectors work for every pair. In the rational 46-dimensional approach, self-adjointness, Jacobi identities, the remaining blocks and a rational simultaneous eigenbasis are all part of the recovery problem. Route 25 imposes conditions on the three slots together.

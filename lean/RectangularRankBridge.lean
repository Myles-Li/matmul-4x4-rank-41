import RectangularCompletion
import MatMulRank.Definitions

/-!
# The rectangular formula and Jeserigk's algorithm type

The external definitions come from Justus42/matmul-rank-n2m, commit
a1e0deb6d5ef38032d64c5b3813ec7a96a49ace0. All dimensions, the field,
and the number of terms are preserved.
-/

namespace RectangularRankBridge

open RectangularCompletion

variable {K : Type*} [Field K] {m n p t : ℕ}

def toAlgorithm (F : Formula K m n p (Fin t)) (h : ∀ A B, F.eval A B = A * B) :
    MatMulRank.BilinearAlgorithm K m n p t :=
  ⟨F.left, F.right, F.output, fun A B => (h A B).symm⟩

theorem formula_iff_algorithm :
    (∃ F : Formula K m n p (Fin t), ∀ A B, F.eval A B = A * B) ↔
      Nonempty (MatMulRank.BilinearAlgorithm K m n p t) := by
  constructor
  · rintro ⟨F, h⟩
    exact ⟨toAlgorithm F h⟩
  · rintro ⟨G⟩
    exact ⟨⟨G.alpha, G.beta, G.coeff⟩, fun A B => (G.correct A B).symm⟩

theorem rank_le_formula_length (F : Formula K m n p (Fin t))
    (h : ∀ A B, F.eval A B = A * B) : MatMulRank.tensorRank K m n p ≤ t :=
  Nat.sInf_le (s := {k : ℕ | Nonempty (MatMulRank.BilinearAlgorithm K m n p k)})
    (show Nonempty (MatMulRank.BilinearAlgorithm K m n p t) from ⟨toAlgorithm F h⟩)

end RectangularRankBridge

#print axioms RectangularRankBridge.formula_iff_algorithm
#print axioms RectangularRankBridge.rank_le_formula_length

import RectangularRankBridge
import MatMulRank.Solution

/-! # Disjoint rectangular restrictions using the proved lower bound of 26 -/

namespace RectangularRank26

open RectangularCompletion
open Module

variable {K : Type*} [Field K] {s t : ℕ}

theorem length_at_least_26 (F : Formula K 4 2 4 (Fin t))
    (h : ∀ A B, F.eval A B = A * B) : 26 ≤ t :=
  (MatMulRank.rank_four_two_four_ge_26 K).trans (RectangularRankBridge.rank_le_formula_length F h)

theorem forty_of_complementary_restrictions
    (P Q : InputPair K 4 2 4 4) (U : Submodule K (Mat K 4 2)) (W : Submodule K (Mat K 2 4))
    (F : Formula K 4 4 4 (Fin s ⊕ Fin t)) (hF : ∀ A B, F.eval A B = A * B)
    (hU : ∀ A ∈ U, ∀ j : Fin t, F.left (.inr j) (P.left A) = 0)
    (hW : ∀ B ∈ W, ∀ i : Fin s, F.right (.inl i) (Q.right B) = 0)
    (hd : finrank K (Mat K 4 2 ⧸ U) + finrank K (Mat K 2 4 ⧸ W) ≤ 3) :
    40 ≤ s + t :=
  RectangularCompletion.forty_of_complementary_restrictions
    (fun _ G h => length_at_least_26 G h) P Q U W F hF hU hW hd

end RectangularRank26

#print axioms MatMulRank.rank_four_two_four_ge_26
#print axioms RectangularRank26.length_at_least_26
#print axioms RectangularRank26.forty_of_complementary_restrictions

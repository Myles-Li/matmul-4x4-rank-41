import TrioLabel

/-! # A uniform rank bound for the three scalar readings -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Five
variable (a : Five r s h k)
include a


theorem label_limit (b : Augmented r.F r.y) (i : Fin 5) {j}
    (m : j ∈ r.cohort (a.t i)) (z : V) :
    rk (augmented r.F (atLabel r (a.t i) j) z) ≤ 2 := by
  let T := (augmented r.F (atLabel r (a.t i) j) r.y).comp
    ((form h k).domRestrict (center r h k))
  have n : LinearMap.ker T ≠ ⊥ := by
    intro e
    have p : a.point = 0 := e.le (show a.point ∈ LinearMap.ker T from a.label_point i m)
    exact r.g.toFrame.left_ne (congrArg Prod.fst (congrArg Subtype.val p))
  have d := T.finrank_range_add_finrank_ker
  rw [a.dimension] at d
  have q := positive_sub n
  have l : rk T ≤ 2 := by unfold rk;omega
  apply le_trans (b _ _)
  change rk (augmented r.F (atLabel r (a.t i) j) r.y) ≤ 2
  rw [rk,← a.augmented_image]
  exact l

theorem transfer {X : Type} [AddCommGroup X] [Module ℂ X]
    (b : Augmented r.F r.y) (i : Fin 5) {j} (m : j ∈ r.cohort (a.t i)) (z : V)
    (T : center r h k →ₗ[ℂ] X) (e : ∀ x : center r h k, sample r h k z x = 0 →
      r.F.left j (vecMulVec (value r h k (a.t i) x) z) = 0 → T x = 0) :
    rk T ≤ 2 := by
  have p := a.label_limit b i m z
  rw [rk,← a.augmented_image] at p
  apply le_trans _ p
  apply rk_mono
  intro x w
  exact e x ((a.reads z x).mp (congrArg Prod.fst w))
    ((a.label_eq i j z x).mp (congrArg Prod.snd w))

end Five

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Five.label_limit
#print axioms Rank41.Radial.Quint.Five.transfer

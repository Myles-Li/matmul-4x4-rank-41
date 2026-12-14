import QuintMoving

/-! # A moving image plane allows at most one exceptional evaluation -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Five
variable {h k : V} (a : Five r s h k)
include a


theorem unique_root (p : ¬Fixed r h k) {t b : ℂ} (m : Root r h k t) (n : Root r h k b) :
    t = b := by
  obtain ⟨q,d⟩ := a.movement p
  obtain ⟨x,u,m⟩ := m
  obtain ⟨y,v,n⟩ := n
  let B := sample r h k
  let X : Centers r h k := ⟨_,m⟩
  let Y : Centers r h k := ⟨_,n⟩
  let U := LinearMap.range (B r.y)
  let R := LinearMap.range (B.flip X)
  let S := LinearMap.range (B.flip Y)
  have l : R ⊔ S ≤ U ⊔ R := by
    refine sup_le le_sup_right ?_
    rintro _ ⟨z,rfl⟩
    exact Pivot.covers d.two d.bound d.center d.hit (a.regular u m) z ⟨Y,rfl⟩
  have i : U ⊓ R ≠ ⊥ := by
    intro e
    exact a.regular u m (e.le (show B r.y X ∈ U ⊓ R from ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩))
  by_contra w
  have j : R ⊓ S = ⊥ := by
    apply bot_unique
    rintro g ⟨j,k⟩
    have e := (graph m j).symm.trans (graph n k)
    have f := sub_eq_zero.mpr e
    rw [← sub_smul] at f
    have z := (smul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr w)
    exact Prod.ext z ((graph m j).trans (by rw [z,smul_zero];rfl))
  have e := Submodule.finrank_sup_add_finrank_inf_eq U R
  have f := Submodule.finrank_sup_add_finrank_inf_eq R S
  have g := Submodule.finrank_mono l
  have b : 2 ≤ finrank ℂ S := Pivot.lower d (a.regular v n)
  have h := positive_sub i
  rw [show finrank ℂ U = 2 from d.two] at e
  rw [j,finrank_bot,add_zero] at f
  omega

end Five

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Five.unique_root

import NinePricesLocal

/-! # Five independent readings for a general member of the pencil -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


namespace General
variable (g : General r s t)
include g

open Motion
variable {u v : localSpace r}

open Cub

theorem five (n : u ≠ 0) (p : ∀ c : ℂ, v ≠ c • u)
    (a : ∀ i, word r u i = 0 → word r v i = 0) : 5 ≤ rk (weight r u) := by
  obtain ⟨I,o,e,f⟩ := essential_subset (F := r.F) g.silent.1 (Ten.Horizontal.mask r (word r u))
  have l : I ⊆ Ten.Horizontal.mask r (word r v) := by
    intro i m
    obtain ⟨q,w⟩ := Ten.Horizontal.mask_iff.mp (o m)
    exact Ten.Horizontal.mask_iff.mpr ⟨a _ q,w⟩
  have j := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (g.in_mask u o)
    (fun b => g.distinct n p ((g.in_mask v l).trans b)))
  have c := j.trans_le (Submodule.finrank_map_le _ _)
  have h := g.cost n
  rw [← f] at h
  by_contra! z
  have i := Ten.Horizontal.limit e r.correct (g.masks I)
    (show 2 ≤ finrank ℂ (directions r.F I (axis0 r)) by omega)
  change rk (weight r u) < finrank ℂ (sectionAt (isolated r.F (perp (axis0 r)) I)
    (perp r.y)) at c
  omega

theorem pair : ∃ u v : localSpace r, u ≠ 0 ∧ (∀ c : ℂ, v ≠ c • u) ∧ 5 ≤ rk (weight r u) := by
  obtain ⟨x,y,b⟩ := Ten.two_generators g.two
  let u : localSpace r := ⟨x,b.first⟩
  let v : localSpace r := ⟨y,b.second⟩
  obtain ⟨a,h⟩ := Ten.Horizontal.general_weight (word r u) (word r v)
  have f : ∀ c : ℂ, u + a • v ≠ c • v := by
    intro c w
    apply b.reverse (c-a)
    have e : u = (c-a) • v := by
      apply add_right_cancel (b := a • v)
      rw [w,← add_smul,sub_add_cancel]
    exact congrArg Subtype.val e
  have n : u + a • v ≠ 0 := fun z => f 0 (by rw [zero_smul,z])
  have p : ∀ c : ℂ, v ≠ c • (u+a • v) := by
    intro c j
    by_cases z : c = 0
    · rw [z,zero_smul] at j
      exact b.independent 0 (by rw [zero_smul];exact congrArg Subtype.val j)
    apply f c⁻¹
    exact (congrArg (fun x : localSpace r => c⁻¹ • x) j).trans (inv_smul_smul₀ z _)
      |>.symm
  refine ⟨_,_,n,p,g.five n p ?_⟩
  have e : word r (u + a • v) = word r u + a • word r v := by
    change Slc.divide r (u.val.val + a • v.val.val) = _
    rw [map_add,map_smul]
  rwa [e]

end General

end Rank41.Nine

#print axioms Rank41.Nine.General.five
#print axioms Rank41.Nine.General.pair

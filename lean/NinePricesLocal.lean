import NineKernel

/-! # An opposite direction is always visible -/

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

theorem visible (n : u ≠ 0) :
    ¬ LinearMap.ker (tailVector r) ≤ LinearMap.ker (weight r u) := by
  intro h
  obtain ⟨I,o,e,f⟩ := essential_subset (F := r.F) g.silent.1 (Ten.Horizontal.mask r (word r u))
  have a : finrank ℂ (directions r.F I (axis0 r)) = 4 := by
    apply le_antisymm ((Submodule.finrank_le _).trans dimV.le)
    have p := g.cost n
    have l := (weight r u).finrank_range_add_finrank_ker
    rw [dimT] at l
    have b := Submodule.finrank_mono h
    rw [g.tail_dim] at b
    rw [f]
    unfold rk at p
    omega
  have j := (Submodule.finrank_mono (g.in_mask u o)).trans (Submodule.finrank_map_le _ _)
  apply Ten.Horizontal.four e r.correct (g.masks I) a _ g.plane_dim (g.support n o)
  have p := g.cost n
  rw [← f,a] at p
  exact le_trans (show 2 ≤ rk (weight r u) by omega) j

theorem not_all : ¬ LinearMap.range (first r) ≤ Ten.vanishOn (horizontal r) := by
  intro p
  have k : LinearMap.ker (tailVector r) = ⊤ :=
    top_unique fun x _ => g.tail_zero (p ⟨x,rfl⟩)
  have a := g.tail_dim
  rw [k,finrank_top,dimT] at a
  contradiction

omit g in
theorem subtract (u v : localSpace r) (c : ℂ) :
    word r (v - c • u) = word r v - c • word r u := by
  change Slc.divide r (v.val.val - c • u.val.val) = _
  rw [map_sub,map_smul]

theorem distinct (n : u ≠ 0) (p : ∀ c : ℂ, v ≠ c • u) :
    ¬LinearMap.range (weight r v) ≤ LinearMap.range (weight r u) := by
  have h (c : ℂ) : Ten.Horizontal.Tests r (axis0 r) (word r v - c • word r u) := by
    rw [← subtract]
    exact g.tests (sub_ne_zero.mpr (p c))
  have l : LinearMap.range (first r) ≤ firstSlot r := by
    rintro _ ⟨x,rfl⟩
    exact (g.panel_cut x).2
  have k := Ten.Horizontal.ratio (g.tests n) h l g.not_all
  unfold weight
  rwa [LinearMap.range_comp,LinearMap.range_comp]

end General

end Rank41.Nine

#print axioms Rank41.Nine.General.visible
#print axioms Rank41.Nine.General.distinct

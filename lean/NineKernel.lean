import NinePanel

/-! # The four-dimensional kernel of the transverse projection -/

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

theorem injective : Function.Injective (first r) := r.panel_inj (silent_free g.silent)

theorem tail_zero {x : T} (h : first r x ∈ Ten.vanishOn (horizontal r)) : tailVector r x = 0 := by
  have p : ¬horizontal r ≤ perp r.y := by
    intro q
    have e : plane r = horizontal r := inf_eq_left.mpr q
    have l := g.plane_dim
    rw [e,show finrank ℂ (horizontal r) = 3 from perp_dim g.silent.1] at l
    contradiction
  obtain ⟨a,b,n⟩ := SetLike.not_le_iff_exists.mp p
  have l := Ten.vanishOn_iff.mp h a b
  rw [g.eq,add_mulVec,outer_apply,outer_apply,show axis0 r ⬝ᵥ a = 0 from b,zero_smul,zero_add] at l
  exact (smul_eq_zero.mp l).resolve_left n

theorem tail_dim : finrank ℂ (LinearMap.ker (tailVector r)) = 4 := by
  apply le_antisymm
  · have l : (LinearMap.ker (tailVector r)).map (first r) ≤ Ten.cuts r (horizontal r) := by
      rintro _ ⟨x,m,rfl⟩
      refine ⟨Ten.vanishOn_iff.mpr fun a b => ?_,(g.panel_cut x).2⟩
      rw [g.eq,LinearMap.mem_ker.mp m,zero_vecMulVec,add_zero,outer_apply,
        show axis0 r ⬝ᵥ a = 0 from b,zero_smul]
    have p := (Submodule.finrank_mono l).trans (Ten.Horizontal.cuts_upper g.silent.1 r)
    rwa [mono_dim _ g.injective] at p
  let f := (LinearMap.inl ℂ V (ℂ × ℂ))
  have i : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  have a : LinearMap.range f ≤ LinearMap.ker (tailVector r) := by
    rintro _ ⟨x,rfl⟩
    change (0 : ℂ) • r.x + (0 : ℂ) • r.p = 0
    rw [zero_smul,zero_add,zero_smul]
  have m := Submodule.finrank_mono a
  rwa [LinearMap.finrank_range_of_inj i,dimV] at m

theorem kernel (n : u ≠ 0) {x : T} (e : weight r u x = 0) : tailVector r x = 0 :=
  g.tail_zero (g.tests n _ (g.panel_cut x).2 e)

theorem cost (n : u ≠ 0) :
    6 ≤ rk (weight r u) + finrank ℂ (directions r.F (Ten.Horizontal.mask r (word r u)) (axis0 r)) := by
  have l : (LinearMap.ker (weight r u)).map (first r) ≤
      Ten.cuts r (plane r) ⊓ LinearMap.ker (Ten.Horizontal.weight r (word r u)) := by
    rintro _ ⟨x,h,rfl⟩
    exact ⟨g.panel_cut x,h⟩
  have p := (Submodule.finrank_mono l).trans ((g.tests n).count t.cov g.silent.1 _)
  rw [mono_dim _ g.injective] at p
  rw [← dimT,← (weight r u).finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left p _

end General

end Rank41.Nine

#print axioms Rank41.Nine.General.tail_dim
#print axioms Rank41.Nine.General.kernel
#print axioms Rank41.Nine.General.cost

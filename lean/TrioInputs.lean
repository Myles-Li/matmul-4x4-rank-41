import TrioWidth

/-! # The two rows of a surviving input -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


theorem decompose {M : Mat4} (m : M ∈ columnsIn a.outerPlane) :
    ∃ x y : V, M = vecMulVec a.z x + vecMulVec a.w y := by
  let T := (rowOuter a.z).coprod (rowOuter a.w)
  have j : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ e
    have c := a.mixed (x := x) (y := y) e
    exact Prod.ext c.1 c.2
  have u : LinearMap.range T ≤ columnsIn a.outerPlane := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact Submodule.add_mem _ (outer_columns (Submodule.mem_sup_left (in_ray _)) _)
      (outer_columns (Submodule.mem_sup_right (in_ray _)) _)
  have eq := Submodule.eq_of_le_of_finrank_le u (by
    rw [columns_dim,a.outer_dim,LinearMap.finrank_range_of_inj j,finrank_prod,dimV])
  obtain ⟨⟨x,y⟩,e⟩ := eq.ge m
  exact ⟨x,y,e.symm⟩

theorem first {M : Mat4} (m : M ∈ a.remaining) : M ∈ firstSlot r := by
  have q := (a.mem_remaining.mp m).2
  exact first_iff.mpr ⟨q _ (Finset.mem_union_right _ (r.ij_subset (by simp))),
    q _ (Finset.mem_union_right _ (r.ij_subset (by simp)))⟩

theorem input_rows {M : Mat4} (m : M ∈ a.remaining) :
    ∃ x y : V, a.f x = 0 ∧ a.g y = 0 ∧ M = vecMulVec a.z x + vecMulVec a.w y := by
  obtain ⟨x,y,j⟩ := a.decompose (a.mem_remaining.mp m).1
  have t : responses r a.z x + responses r a.w y = 0 := by
    have b : (r.A.prod r.N) M = 0 := a.first m
    rw [j,map_add] at b
    exact b
  have q := congrArg a.l₀ t
  have p := congrArg a.l₁ t
  rw [map_add,a.crossed a.root₁ a.eig₀ a.diff,add_zero,map_zero] at q
  rw [map_add,a.crossed a.root₀ a.eig₁ a.diff.symm,zero_add,map_zero] at p
  exact ⟨x,y,q,p,j⟩

theorem kills (p : Augmented r.F r.y) (n : finrank ℂ a.remaining ≤ 5) :
    ∃ l : V, l ≠ 0 ∧ ∀ M ∈ a.remaining, M *ᵥ l = 0 := by
  obtain ⟨l,e⟩ := dot_form a.f
  refine ⟨l,fun t => a.nonzero.1 (by rw [e,t,dotProduct_zero]),fun M m => ?_⟩
  obtain ⟨x,y,j,k,b⟩ := a.input_rows m
  have h : a.f y = 0 := (a.same_kernel p n).ge (show y ∈ LinearMap.ker a.g from k)
  rw [b,add_mulVec,outer_apply,outer_apply,← e,← e,j,h,zero_smul,zero_smul,add_zero]

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.input_rows
#print axioms Rank41.Radial.Quint.Trio.kills

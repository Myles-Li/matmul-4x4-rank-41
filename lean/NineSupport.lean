import NineGeneral

/-! # The column support of a local pair -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


namespace General
variable (g : General r s t)
include g

theorem plane_dim : finrank ℂ (plane r) = 2 := by
  apply Ten.Horizontal.section_dim (perp_dim g.silent.1)
  obtain ⟨w,l,n⟩ := silent_free g.silent
  let v := r.v - ((axis0 r ⬝ᵥ r.v) / (axis0 r ⬝ᵥ w)) • w
  have p : v ∈ horizontal r := by
    change axis0 r ⬝ᵥ v = 0
    simp only [v,dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ n,sub_self]
  intro j
  have e := ann_iff.mp j v p
  simp [v,dotProduct_sub,dotProduct_smul,l,r.yv] at e

theorem outside (I : Masks) (h : plane r ≤ Ten.Horizontal.fixed r I) :
    horizontal r ≤ Ten.Horizontal.fixed r I := by
  let U := horizontal r ⊓ Ten.Horizontal.fixed r I
  have a : plane r ≤ U := le_inf inf_le_left h
  by_contra b
  have z : U < horizontal r := lt_of_le_not_ge inf_le_left (fun l => b (l.trans inf_le_right))
  have j := Submodule.finrank_lt_finrank_of_lt z
  rw [show finrank ℂ (horizontal r) = 3 from perp_dim g.silent.1] at j
  have w : plane r = U := Submodule.eq_of_le_of_finrank_le a (by
    rw [g.plane_dim];exact Nat.le_of_lt_succ j)
  have k : r.y ∈ ann U := ann_iff.mpr fun x l => (w.ge l).2
  have e : ann U = ⊤ := g.avoids ((r.i,r.j),I) k
  have d := ann_dim U
  rw [e,finrank_top,dimV,← w,g.plane_dim] at d
  contradiction

variable {u : localSpace r}

theorem grid_ker (n : u ≠ 0) :
    LinearMap.ker (r.pairedGrid u.val) = normalSpace r.y (axis0 r) := by
  have l : normalSpace r.y (axis0 r) ≤ LinearMap.ker (r.pairedGrid u.val) :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (r.grid_y u.val))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr u.property)
  have d := (r.pairedGrid u.val).finrank_range_add_finrank_ker
  have k := grid_rank g.chart.no (u := u.val) (fun z => n (Subtype.ext z))
  rw [dimV] at d
  unfold rk at k
  exact (Submodule.eq_of_le_of_finrank_le l (by
    rw [dim_normalSpace r.g.toFrame.right_ne (silent_free g.silent)];omega)).symm

theorem plane_le (n : u ≠ 0) {C : Submodule ℂ V} (x : u.val.val ∈ columnsIn C)
    (p : r.mate u.val ∈ columnsIn C) : plane r ≤ C := by
  rw [← ann_ann C]
  intro b j
  apply ann_iff.mpr
  intro a h
  have l : a ∈ LinearMap.ker (r.pairedGrid u.val) := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    apply Prod.ext
    · change vecMul a u.val.val = 0
      exact dot_tests fun v => by
        rw [dotProduct_comm,← dotProduct_mulVec];exact ann_iff.mp h _ (x _)
    change vecMul a (r.mate u.val) = 0
    exact dot_tests fun v => by
      rw [dotProduct_comm,← dotProduct_mulVec];exact ann_iff.mp h _ (p _)
  rw [g.grid_ker n] at l
  obtain ⟨v,k,w,f,rfl⟩ := Submodule.mem_sup.mp l
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp k
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp f
  rw [dotProduct_comm,add_dotProduct,smul_dotProduct,smul_dotProduct,show r.y ⬝ᵥ b = 0 from j.2,
    show axis0 r ⬝ᵥ b = 0 from j.1,smul_zero,smul_zero,zero_add]

end General

end Rank41.Nine

#print axioms Rank41.Nine.General.outside
#print axioms Rank41.Nine.General.plane_le

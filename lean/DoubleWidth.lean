import DoubleShrink

/-! # The normalized slices span three dimensions -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace System
variable (g : System t)
include g

theorem width : 3 ≤ finrank ℂ (LinearMap.range t.A) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := End ℂ r.pairSpace)
  obtain ⟨c,d,n⟩ := t.two_tests g.no (by rw [g.dim];decide)
  have : Nontrivial r.pairSpace := finrank_pos_iff.mp (by rw [g.dim];decide)
  have e : t.A t.b ≠ 0 := by
    obtain ⟨v,h⟩ := exists_ne (0 : r.pairSpace)
    exact fun k => h ((t.normalized v).symm.trans (LinearMap.congr_fun k v))
  have q : t.A c ∉ Submodule.span ℂ {t.A t.b} := by
    intro h
    obtain ⟨a,k⟩ := Submodule.mem_span_singleton.mp h
    apply n
    apply eigenline_of_commute
    intro x
    rw [← k,LinearMap.smul_apply,LinearMap.smul_apply,t.normalized,t.normalized,map_smul]
  by_contra! l
  obtain ⟨a,b,h⟩ := pair_expansion (S := LinearMap.range t.A)
    (Nat.le_of_lt_succ l) ⟨_,rfl⟩ e ⟨_,rfl⟩ q _ ⟨d,rfl⟩
  apply n
  apply eigenline_of_commute
  intro x
  rw [h,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,t.normalized,
    map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    t.normalized]

theorem only_axis : LinearMap.ker t.A = ray r.y := by
  have h := balance ⊤ t.A
  rw [Submodule.map_top,top_inf_eq,finrank_top,dimV] at h
  have a := g.width
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      (show t.A r.y = 0 from LinearMap.ext fun u => t.read_y u)
  rw [ray,finrank_span_singleton r.g.toFrame.right_ne]
  omega

theorem test_zero {a : V} (h : ∀ u, t.res (t.A a u) = 0) : a ∈ ray r.y := by
  rw [← g.only_axis,LinearMap.mem_ker]
  apply LinearMap.ext
  intro u
  have k : t.A a u ∈ t.nullRows :=
    (t.null_iff _).mpr fun c => (t.res_switch u c a).trans (h _)
  rwa [g.clear,Submodule.mem_bot] at k

end System

end Rank41.Ten

#print axioms Rank41.Ten.System.width
#print axioms Rank41.Ten.System.test_zero

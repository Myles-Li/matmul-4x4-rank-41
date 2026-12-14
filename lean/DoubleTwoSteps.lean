import DoubleShift

/-! # Two independent central rows detect a nonzero slice -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace System
variable (g : System t)
include g

theorem ker_slice {a : V} (n : a ∉ ray r.y) :
    finrank ℂ (LinearMap.ker (t.A a)) ≤ 2 := by
  let H := LinearMap.ker (t.res.comp (t.A a))
  have z : H ≠ ⊤ := fun l => n (g.test_zero (fun u =>
    show u ∈ H from l.ge Submodule.mem_top))
  have d : finrank ℂ H ≤ 3 := by
    have k := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr z)
    rw [finrank_top,g.dim] at k
    exact Nat.le_of_lt_succ k
  apply le_trans _ (g.shrink z d)
  apply Submodule.finrank_mono
  intro u h
  apply inner_iff.mpr
  intro c
  change t.res (t.A a (t.A c u)) = 0
  rw [t.res_switch,LinearMap.mem_ker.mp h,map_zero,map_zero]

theorem two_steps {u v : r.pairSpace} (n : u ≠ 0)
    (h : v ∉ Submodule.span ℂ {u})
    (m : ∀ a b, t.comm a b u = 0 ∧ t.comm a b v = 0) {a : V}
    (x : t.A a u = 0) (y : t.A a v = 0) : a ∈ ray r.y := by
  by_contra bad
  have k : Preserved t (LinearMap.ker (t.A a)) := by
    intro c w hw
    obtain ⟨p,q,rfl⟩ := pair_expansion (g.ker_slice bad) x n y h w hw
    obtain ⟨b,d⟩ := m a c
    rw [t.comm_apply,sub_eq_zero,x,map_zero] at b
    rw [t.comm_apply,sub_eq_zero,y,map_zero] at d
    rw [LinearMap.mem_ker,map_add,map_smul,map_smul,map_add,map_smul,map_smul,
      b,d,smul_zero,smul_zero,add_zero]
  have e := g.irreducible k (by
    intro l
    have s : u ∈ LinearMap.ker (t.A a) := x
    exact n (show u ∈ (⊥ : Submodule ℂ r.pairSpace) from l ▸ s))
  have q := g.ker_slice bad
  rw [e,finrank_top,g.dim] at q
  contradiction

end System

end Rank41.Ten

#print axioms Rank41.Ten.System.ker_slice
#print axioms Rank41.Ten.System.two_steps

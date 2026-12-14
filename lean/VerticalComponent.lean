import VerticalKernelMeet

/-! # A nonzero scalar component and its hyperplane -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Vertical.Witness
variable {v : Vertical d} (w : v.Witness)


def component (b : V) := (dotLeft b).comp w.q

def read (r : Radial 40) (b : V) := (atCol b).comp (out r.F)

theorem read_values (b a : V) : read r b (w.values a) = (2 * w.component b a) • a := by
  rw [read,LinearMap.comp_apply,w.identity,atCol_apply,two_nsmul,add_mulVec,outer_apply,
    dotProduct_comm,two_mul,add_smul]
  rfl

theorem component_ne : ∃ b a : V, w.component b a ≠ 0 := by
  by_contra! h
  apply w.q_ne
  exact LinearMap.ext fun a => dot_tests fun b => h b a

theorem hyperplane {f : V →ₗ[ℂ] ℂ} {a : V} (n : f a ≠ 0) :
    finrank ℂ (LinearMap.ker f) = 3 := by
  have h : LinearMap.ker f ≠ ⊤ := fun e => n (e.ge (Submodule.mem_top (x := a)))
  have k := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top,dimV] at k
  exact le_antisymm (Nat.le_of_lt_succ k) (three f)

theorem mixed_zero {b x y : V} (e : w.values (x+y) = w.values x + w.values y)
    (h : w.component b x = 0) (n : x ≠ 0) : w.component b y = 0 := by
  have k := congrArg (read r b) e
  rw [map_add,w.read_values,w.read_values,w.read_values,map_add,h,mul_zero,zero_smul,
    zero_add,zero_add,smul_add,add_eq_right] at k
  exact (mul_eq_zero.mp ((smul_eq_zero.mp k).resolve_right n)).resolve_left (by norm_num)

theorem shift {i : Fin 40} {x : V} (h : x ∈ w.axis i) (a : V) :
    w.values (a+x) i = w.values a i ∧ w.values x i = 0 := by
  obtain ⟨g,k⟩ := w.axis_iff.mp h
  simp only [values,map_add,g,k,add_zero,mul_zero,and_self]

end Vertical.Witness
end Rank41.Ten

#print axioms Rank41.Ten.Vertical.Witness.read_values
#print axioms Rank41.Ten.Vertical.Witness.component_ne
#print axioms Rank41.Ten.Vertical.Witness.mixed_zero

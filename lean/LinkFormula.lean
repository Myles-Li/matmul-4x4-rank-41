import LinkWords

/-! # The row equations on the kernel of evaluation -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


namespace Model

def lhs (i : Fin 40) (l : DualX) : Source r →ₗ[ℂ] ℂ :=
  (r.F.left i).comp ((firstSlot r).subtype.comp (LinearMap.applyₗ (m.channel i l)))

def rhs (i : Fin 40) (l : DualX) : Source r →ₗ[ℂ] ℂ :=
  (r.F.right i).comp ((m.assemble l).comp m.response) +
    (LinearMap.proj i).comp ((m.residual l).comp m.evaluation)

theorem elementary (i : Fin 40) (off : i ∉ r.I) (l : DualX) (x : X) (M : firstSlot r) :
    m.lhs i l (simple x M) = m.rhs i l (simple x M) := by
  change r.F.left i (simple x M (m.channel i l)).val =
    r.F.right i (m.assemble l (m.response (simple x M))) +
      m.residual l (m.evaluation (simple x M)) i
  rw [m.assemble_simple,m.residual_simple,simple_apply,Submodule.coe_smul,map_smul,
    m.channel_at,smul_eq_mul,mul_comm]
  have e : ¬(i = r.i ∨ i = r.j) := fun a => off (r.ij_subset (by simpa using a))
  have h := congrFun (m.choose_words.choose_spec (m.link l x) M.val (first_iff.mp M.property)) i
  rw [Pi.add_apply,ev,if_neg e] at h
  exact h

theorem formula (i : Fin 40) (off : i ∉ r.I) (f : Source r)
    (h : f ∈ LinearMap.ker m.evaluation) (l : DualX) :
    r.F.left i (f (m.channel i l)).val = r.F.right i (m.assemble l (m.response f)) := by
  have q : m.lhs i l f = m.rhs i l f := by
    rw [expansion f,map_sum,map_sum]
    exact Finset.sum_congr rfl fun _ _ => m.elementary _ off l _ _
  change r.F.left i (f _).val = r.F.right i (m.assemble l (m.response f)) +
    m.residual l (m.evaluation f) i at q
  rwa [LinearMap.mem_ker.mp h,map_zero,Pi.zero_apply,add_zero] at q

end Model

end Rank41.Ten

#print axioms Rank41.Ten.Model.formula

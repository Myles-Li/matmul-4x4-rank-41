import VerticalValues

/-! # Planes cut out by the two factors -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Vertical.Witness
variable {v : Vertical d} (w : v.Witness)


def axis (i : Fin 40) := LinearMap.ker (v.form i) ⊓ LinearMap.ker (w.second i)

theorem axis_iff {i : Fin 40} {a : V} :
    a ∈ w.axis i ↔ v.form i a = 0 ∧ w.second i a = 0 := Iff.rfl

theorem three (f : V →ₗ[ℂ] ℂ) : 3 ≤ finrank ℂ (LinearMap.ker f) := by
  have b := f.finrank_range_add_finrank_ker
  have c := (LinearMap.range f).finrank_le
  rw [dimV] at b
  rw [finrank_self] at c
  omega

theorem axis_dim (i : Fin 40) : 2 ≤ finrank ℂ (w.axis i) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (v.form i)) (LinearMap.ker (w.second i))
  exact (show ∀ a b c d : ℕ, a+b=c+d → a ≤ 4 → 3 ≤ c → 3 ≤ d → 2 ≤ b by
    intros;omega) _ _ _ _ h (Submodule.finrank_le _ |>.trans dimV.le) (three _) (three _)

theorem tilted {i : Fin 40} (k : finrank ℂ (w.axis i) ≤ 2) : w.column i ∉ ray v.z := by
  intro h
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp h
  have j : LinearMap.ker (v.form i) ≤ w.axis i := by
    intro a m
    refine ⟨m,LinearMap.mem_ker.mpr ?_⟩
    rw [second,LinearMap.comp_apply,LinearMap.comp_apply,atCol_apply,← e,mulVec_smul,
      v.lift_at,map_smul,LinearMap.mem_ker.mp m,smul_zero]
  exact (by decide : ¬3 ≤ 2) ((three _).trans ((Submodule.finrank_mono j).trans k))

theorem test (i : Fin 40) (a b : V) :
    w.condition i (vecMulVec a b) =
      (b ⬝ᵥ w.column i) * v.form i a - (b ⬝ᵥ v.z) * w.second i a := by
  simp only [condition,LinearMap.sub_apply,LinearMap.comp_apply,atCol_apply,outer_apply,map_smul,
    smul_eq_mul]

theorem axis_test {i : Fin 40} (k : finrank ℂ (w.axis i) ≤ 2) (a : V) :
    a ∈ w.axis i ↔ ∀ b, vecMulVec a b ∈ LinearMap.ker (w.condition i) := by
  simp only [axis_iff,LinearMap.mem_ker,w.test]
  constructor
  · rintro ⟨h,l⟩ b
    rw [h,l,mul_zero,mul_zero,sub_zero]
  intro h
  have q : v.form i a = 0 := by
    by_contra n
    apply w.tilted k
    apply annihilator_ray
    intro b m
    have e := h b
    rw [dotProduct_comm b v.z,m,zero_mul,sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_right n
  have e := h r.y
  rw [q,mul_zero,v.norm,one_mul,zero_sub,neg_eq_zero] at e
  exact ⟨q,e⟩

end Vertical.Witness
end Rank41.Ten

#print axioms Rank41.Ten.Vertical.Witness.axis_dim
#print axioms Rank41.Ten.Vertical.Witness.axis_test

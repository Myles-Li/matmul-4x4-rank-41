import TenMinors

/-! # Ten relations on the equations of degree five -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Equations
variable (e : Equations)

def relations : Duo × Duo →ₗ[ℂ] Duo × Duo where
  toFun w :=
    ((w.1.1 * minor e.g e.q + w.1.2 * minor e.g e.p + w.2.1 * minor e.q e.p,
      w.2.2 * minor e.q e.p - w.1.1 * minor e.f e.q - w.1.2 * minor e.f e.p),
     (w.1.1 * minor e.f e.g - w.2.1 * minor e.f e.p - w.2.2 * minor e.g e.p,
      w.1.2 * minor e.f e.g + w.2.1 * minor e.f e.q + w.2.2 * minor e.g e.q))
  map_add' w z := by
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [Prod.fst_add,Prod.snd_add,add_mul] <;> abel
  map_smul' a w := by
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,smul_add,smul_sub]

theorem relations_zero (w : Duo × Duo) : e.applyFour (e.relations w) = 0 := by
  apply Prod.ext <;> simp only [relations,LinearMap.coe_mk,AddHom.coe_mk,four_eq,
    combine,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,minor] <;> ring

theorem relations_mem {w : Duo × Duo} (h : w ∈ sources 0) :
    e.relations w ∈ sources 3 := by
  have x := h.1
  have y := h.2
  have fg := minor_mem e.lf e.lg
  have fq := minor_mem e.lf e.sq
  have fp := minor_mem e.lf e.sp
  have gq := minor_mem e.lg e.sq
  have gp := minor_mem e.lg e.sp
  have qp := minor_mem e.sq e.sp
  exact ⟨⟨(forms 4).add_mem ((forms 4).add_mem (mul_forms x.1 gq)
    (mul_forms x.2 gp)) (mul_forms y.1 qp),
    (forms 4).sub_mem ((forms 4).sub_mem (mul_forms y.2 qp)
    (mul_forms x.1 fq)) (mul_forms x.2 fp)⟩,
    ⟨(forms 3).sub_mem ((forms 3).sub_mem (mul_forms x.1 fg)
    (mul_forms y.1 fp)) (mul_forms y.2 gp),
    (forms 3).add_mem ((forms 3).add_mem (mul_forms x.2 fg)
    (mul_forms y.1 fq)) (mul_forms y.2 gq)⟩⟩

end Equations

end Rank41.Ten

#print axioms Rank41.Ten.Equations.relations_zero
#print axioms Rank41.Ten.Equations.relations_mem

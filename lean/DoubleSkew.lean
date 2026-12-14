import DoublePerturb

/-! # Sixty-four coefficients for skew relations -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


abbrev Links := ↥(forms 3) × ↥(binary 2) × ↥(binary 2) × ↥(forms 1)

theorem links_dim : finrank ℂ Links = 64 := by
  simp only [Links,finrank_prod,dim_forms,dim_binary]
  decide

def weave (f g q p : Ring4) : Links →ₗ[ℂ] Duo × Duo where
  toFun x :=
    let a := x.1.val
    let b := x.2.1.val
    let c := x.2.2.1.val
    let u := x.2.2.2.val
    ((a*g + b.1*q + b.2*p, c.1*q + c.2*p - a*f),
     (u*p - b.1*f - c.1*g, -(u*q + b.2*f + c.2*g)))
  map_add' a b := by
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,add_mul] <;> abel
  map_smul' a b := by
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,smul_mul_assoc,smul_add,
        smul_sub,smul_neg,RingHom.id_apply]

theorem weave_mem {f g q p : Ring4} (a : f ∈ forms 1) (b : g ∈ forms 1)
    (c : q ∈ forms 2) (d : p ∈ forms 2) (x : Links) :
    weave f g q p x ∈ Equations.sources 3 := by
  have h := x.1.property
  have i := x.2.1.property
  have j := x.2.2.1.property
  have k := x.2.2.2.property
  exact ⟨⟨(forms 4).add_mem ((forms 4).add_mem (mul_forms h b) (mul_forms i.1 c))
      (mul_forms i.2 d),
    (forms 4).sub_mem ((forms 4).add_mem (mul_forms j.1 c) (mul_forms j.2 d))
      (mul_forms h a)⟩,
    ⟨(forms 3).sub_mem ((forms 3).sub_mem (mul_forms k d) (mul_forms i.1 a)) (mul_forms j.1 b),
    (forms 3).neg_mem ((forms 3).add_mem
      ((forms 3).add_mem (mul_forms k c) (mul_forms i.2 a)) (mul_forms j.2 b))⟩⟩

abbrev Inputs := ↥(Equations.sources 3) × ↥(Equations.sources 3)

theorem inputs_dim : finrank ℂ Inputs = 220 := by
  simp only [Inputs,finrank_prod,Equations.source_dim]
  decide

namespace Equations
variable (e : Equations)

def leftWeave : Links →ₗ[ℂ] sources 3 :=
  (weave e.f.1 e.g.1 e.q.1 e.p.1).codRestrict _
    (weave_mem e.lf.1 e.lg.1 e.sq.1 e.sp.1)

def rightWeave : Links →ₗ[ℂ] sources 3 :=
  (weave e.f.2 e.g.2 e.q.2 e.p.2).codRestrict _
    (weave_mem e.lf.2 e.lg.2 e.sq.2 e.sp.2)

def relationsPair : Links →ₗ[ℂ] Inputs := e.rightWeave.prod (-e.leftWeave)

end Equations

end Rank41.Ten

#print axioms Rank41.Ten.links_dim
#print axioms Rank41.Ten.weave_mem
#print axioms Rank41.Ten.inputs_dim

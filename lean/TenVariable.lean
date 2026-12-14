import TenTwelve

/-! # Linear forms and homogeneous products -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


open MvPolynomial

def letter : V →ₗ[ℂ] Ring4 where
  toFun a := ∑ i, a i • X i
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp only [RingHom.id_apply,Pi.smul_apply,Finset.smul_sum,smul_assoc]

theorem letter_mem (a : V) : letter a ∈ forms 1 :=
  (forms 1).sum_mem (fun i _ => (forms 1).smul_mem _ (isHomogeneous_X ℂ i))

theorem letter_eval (a x : V) : eval x (letter a) = a ⬝ᵥ x := by
  change eval x (∑ i, a i • X i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_C_mul,map_mul,eval_C,eval_X]

theorem letter_bij : LinearMap.range letter = forms 1 := by
  have p : Function.Injective letter := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a e
    apply dot_tests
    intro x
    rw [dotProduct_comm,← letter_eval,e,map_zero]
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨a,rfl⟩
    exact letter_mem a
  rw [LinearMap.finrank_range_of_inj p,dim_forms,dimV]
  decide

theorem forms_product (n : ℕ) : forms (n+1) = forms n * forms 1 := by
  unfold forms
  rw [← homogeneousSubmodule_one_pow, pow_succ,homogeneousSubmodule_one_pow]

theorem forms_induction {n : ℕ} {C : Ring4 → Prop} {f : Ring4}
    (h : f ∈ forms (n+1))
    (p : ∀ a ∈ forms n, ∀ b, C (a * letter b))
    (s : ∀ x y, C x → C y → C (x + y)) : C f := by
  rw [forms_product] at h
  refine Submodule.mul_induction_on h ?_ s
  intro a ha b hb
  rw [← letter_bij] at hb
  obtain ⟨v,rfl⟩ := hb
  exact p a ha v

end Rank41.Ten

#print axioms Rank41.Ten.letter_bij
#print axioms Rank41.Ten.forms_induction

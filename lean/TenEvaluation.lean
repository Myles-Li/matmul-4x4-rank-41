import TenSupplement

/-! # Evaluation at a point of the inner hyperplane -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


open MvPolynomial

def value (x : V) (s : Two) : Duo →ₗ[ℂ] ℂ where
  toFun u := s.1 * eval x u.1 + s.2 * eval x u.2
  map_add' u v := by simp only [Prod.fst_add,Prod.snd_add,map_add,mul_add];ring
  map_smul' c u := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_C_mul,map_mul,eval_C,
      RingHom.id_apply,smul_eq_mul]
    ring

theorem value_at (x : V) (s : Two) (u : Duo) :
    value x s u = s.1 * eval x u.1 + s.2 * eval x u.2 := rfl

def sample (n : ℕ) (x : V) (s : Two) : FormsDual n := (value x s).domRestrict (binary n)

theorem sample_one (x : V) (s : Two) (a b : V) :
    sample 1 x s (lineForms (a,b)) = s.1 * (a ⬝ᵥ x) + s.2 * (b ⬝ᵥ x) := by
  change value x s (letter a,letter b) = _
  rw [value_at,letter_eval,letter_eval]

theorem sample_ne {x : V} {s : Two} (n : x ≠ 0) (m : s ≠ 0) : sample 1 x s ≠ 0 := by
  obtain ⟨a,h⟩ := normalized_dot n
  rw [dotProduct_comm] at h
  intro w
  have u := sample_one x s a 0
  have v := sample_one x s 0 a
  rw [w,LinearMap.zero_apply,h,zero_dotProduct,mul_zero,mul_one,add_zero] at u
  rw [w,LinearMap.zero_apply,h,zero_dotProduct,mul_zero,mul_one,zero_add] at v
  exact m (Prod.ext u.symm v.symm)

theorem sample_down (n : ℕ) (x : V) (s : Two) (a : V) :
    down n (sample (n+1) x s) a = (a ⬝ᵥ x) • sample n x s := by
  apply LinearMap.ext
  intro w
  change value x s (w.val.1 * letter a,w.val.2 * letter a) =
    (a ⬝ᵥ x) * value x s w.val
  rw [value_at,value_at,map_mul,map_mul,letter_eval]
  ring

theorem combine_value (x : V) (s : Two) (a b u : Duo) :
    value x s (combine a b u) = eval x u.1 * value x s a + eval x u.2 * value x s b := by
  simp only [value_at,combine,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_mul]
  ring

end Rank41.Ten

#print axioms Rank41.Ten.sample_down
#print axioms Rank41.Ten.sample_ne
#print axioms Rank41.Ten.combine_value

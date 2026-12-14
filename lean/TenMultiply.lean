import TenVariable

/-! # Contraction in the dual homogeneous spaces -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


def byLetter : V →ₗ[ℂ] Duo →ₗ[ℂ] Duo where
  toFun b :=
    { toFun := fun w => (w.1 * letter b,w.2 * letter b)
      map_add' := fun w z => by simp only [Prod.fst_add,Prod.snd_add,add_mul];rfl
      map_smul' := fun a w => by
        simp only [Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,RingHom.id_apply];rfl }
  map_add' a b := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.coe_mk,AddHom.coe_mk,map_add,mul_add,LinearMap.add_apply];rfl
  map_smul' c b := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.coe_mk,AddHom.coe_mk,map_smul,mul_smul_comm,
      LinearMap.smul_apply,RingHom.id_apply];rfl

theorem byLetter_mem {n : ℕ} (b : V) {w : Duo} (m : w ∈ binary n) :
    byLetter b w ∈ binary (n+1) :=
  ⟨mul_forms m.1 (letter_mem b),mul_forms m.2 (letter_mem b)⟩

def up (n : ℕ) : V →ₗ[ℂ] binary n →ₗ[ℂ] binary (n+1) where
  toFun b := ((byLetter b).comp (binary n).subtype).codRestrict _ fun w =>
    byLetter_mem b w.property
  map_add' a b := LinearMap.ext fun w =>
    Subtype.ext (LinearMap.congr_fun (map_add byLetter a b) w.val)
  map_smul' a b := LinearMap.ext fun w =>
    Subtype.ext (LinearMap.congr_fun (map_smul byLetter a b) w.val)

theorem up_flip (n : ℕ) (a b : V) (x : binary n) :
    up (n+1) a (up n b x) = up (n+1) b (up n a x) := by
  apply Subtype.ext
  exact Prod.ext (mul_right_comm x.val.1 (letter b) (letter a))
    (mul_right_comm x.val.2 (letter b) (letter a))

abbrev FormsDual (n : ℕ) := Module.Dual ℂ (binary n)

def down (n : ℕ) : FormsDual (n+1) →ₗ[ℂ] V →ₗ[ℂ] FormsDual n where
  toFun f :=
    { toFun := fun b => f.comp (up n b)
      map_add' := fun a b => LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
      map_smul' := fun c b => LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem down_at (n : ℕ) (f : FormsDual (n+1)) (b : V) (x : binary n) :
    down n f b x = f (up n b x) := rfl

theorem down_swap (n : ℕ) (f : FormsDual (n+2)) (a b : V) :
    down n (down (n+1) f a) b = down n (down (n+1) f b) a :=
  LinearMap.ext fun x => congrArg f (up_flip n a b x)

end Rank41.Ten

#print axioms Rank41.Ten.up_flip
#print axioms Rank41.Ten.down_swap

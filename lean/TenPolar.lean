import TenLinear

/-! # Quadratic functionals are pairs of symmetric tensors -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


def symmetricForms : Submodule ℂ (End ℂ V) where
  carrier := {w | Twv.Sym w}
  zero_mem' _ _ := by simp
  add_mem' {u v} h k a b := by
    simp only [LinearMap.add_apply,dotProduct_add,h a b,k a b]
  smul_mem' c u h a b := by
    simp only [LinearMap.smul_apply,dotProduct_smul,h a b]

theorem sym_bound : finrank ℂ symmetricForms ≤ 10 :=
  symmetric_dim _ ⊤ (fun _ h => h) (fun _ _ _ => Submodule.mem_top) 4
    (by rw [finrank_top,dimV])

def polar (s : Two) : FormsDual 2 →ₗ[ℂ] End ℂ V :=
  (LinearMap.compRight ℂ (vector s)).comp (down 1)

theorem polar_at (s : Two) (w : FormsDual 2) (a : V) :
    polar s w a = vector s (down 1 w a) := rfl

theorem polar_sym (s : Two) (w : FormsDual 2) : polar s w ∈ symmetricForms := by
  intro a b
  rw [polar_at,polar_at,vector_dot,vector_dot,down_at,down_at]
  suffices up 1 b (direction s a) = up 1 a (direction s b) by rw [this]
  apply Subtype.ext
  change (letter (s.1 • a) * letter b,letter (s.2 • a) * letter b) =
    (letter (s.1 • b) * letter a,letter (s.2 • b) * letter a)
  simp only [map_smul,smul_mul_assoc,mul_comm (letter a)]

def polarPair : FormsDual 2 →ₗ[ℂ] symmetricForms × symmetricForms :=
  ((polar e₀).codRestrict _ (polar_sym e₀)).prod ((polar e₁).codRestrict _ (polar_sym e₁))

theorem onto_monoid {X Y : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] [Module.Finite ℂ Y] {L : X →ₗ[ℂ] Y}
    (i : Function.Injective L) (d : finrank ℂ Y ≤ finrank ℂ X) : Function.Surjective L := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Y)
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_le le_top
  rwa [finrank_top,LinearMap.finrank_range_of_inj i]

theorem polar_bij : Function.Bijective polarPair := by
  have i : Function.Injective polarPair := by
    intro w z e
    apply down_inj 1
    apply LinearMap.ext
    intro a
    apply vectors_bij.1
    exact Prod.ext (LinearMap.congr_fun (congrArg (fun x => x.1.val) e) a)
      (LinearMap.congr_fun (congrArg (fun x => x.2.val) e) a)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥symmetricForms)
  refine ⟨i,onto_monoid i ?_⟩
  rw [finrank_prod,Subspace.dual_finrank_eq,dim_binary]
  exact (Nat.add_le_add sym_bound sym_bound).trans (by decide)

end Rank41.Ten

#print axioms Rank41.Ten.polar_sym
#print axioms Rank41.Ten.polar_bij

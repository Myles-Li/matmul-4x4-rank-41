import TwvArray

/-! # The restriction to the pencil costs at most two dimensions per coordinate -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


variable {E U : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

namespace Coordinates
variable (C : E →ₗ[ℂ] U →ₗ[ℂ] V)

omit [FiniteDimensional ℂ E] in
theorem tests_lower (d : finrank ℂ U = 6) (B : Submodule ℂ (Tuples U →ₗ[ℂ] ℂ)) :
    24 ≤ finrank ℂ B + finrank ℂ (LinearMap.ker B.subtype.flip) := by
  have z : finrank ℂ (Tuples U) = 24 := by simp [Tuples,Module.finrank_pi_fintype,d]
  have b := B.subtype.flip.finrank_range_add_finrank_ker
  have u := Submodule.finrank_le (LinearMap.range B.subtype.flip)
  rw [finrank_linearMap,finrank_self,mul_one] at u
  rw [← z,← b]
  exact Nat.add_le_add_right u _

def inspect (X : Submodule ℂ (Tuples U)) (A : Submodule ℂ E) :
    X →ₗ[ℂ] A →ₗ[ℂ] Mat4 :=
  ((A.subtype.lcomp ℂ Mat4).comp (array C)).domRestrict X

theorem inspect_rank (A : Submodule ℂ E) (X : Submodule ℂ (Tuples U))
    (h : ∀ x ∈ X, ∀ e ∈ A, array C x e ∈ orthMat (firstSlot r)) :
    finrank ℂ (LinearMap.range (inspect C X A)) ≤ finrank ℂ A * 2 := by
  let H := orthMat (firstSlot r)
  have d : finrank ℂ H = 2 := by
    have m := orthMat_dim (firstSlot r)
    rw [first_dim] at m
    exact Nat.add_left_cancel m
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
  let f : X →ₗ[ℂ] A →ₗ[ℂ] H :=
    { toFun := fun x => (inspect C X A x).codRestrict H (fun a => h _ x.property _ a.property)
      map_add' := fun x y => LinearMap.ext fun e => Subtype.ext
        (LinearMap.congr_fun (map_add (inspect C X A) x y) e)
      map_smul' := fun a x => LinearMap.ext fun e => Subtype.ext
        (LinearMap.congr_fun (map_smul (inspect C X A) a x) e) }
  have s : rk (inspect C X A) ≤ rk f := by
    apply rk_mono
    intro x e
    exact LinearMap.ext fun a => congrArg (fun b : H => b.val) (LinearMap.congr_fun e a)
  have q := Submodule.finrank_le (LinearMap.range f)
  rw [finrank_linearMap,d] at q
  exact s.trans q

end Coordinates

end Rank41.Twv

#print axioms Rank41.Twv.Coordinates.inspect_rank

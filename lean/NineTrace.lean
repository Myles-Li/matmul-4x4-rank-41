import NineSlides
import TwvCommutator

/-! # A cyclic vector in the image line forces commutation -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

def Generates (A B : End ℂ X) (z : X) :=
  ∀ U : Submodule ℂ X, z ∈ U → (∀ x ∈ U, A x ∈ U) → (∀ x ∈ U, B x ∈ U) → U = ⊤

theorem commutes {A B : End ℂ X} {z : X} {l : X →ₗ[ℂ] ℂ}
    (g : Generates A B z) (e : A * B - B * A = l.smulRight z) : ∀ x, A (B x) = B (A x) := by
  let W : Submodule ℂ X := {
    carrier := {x | ∀ i j : ℕ, l ((A ^ i) ((B ^ j) x)) = 0}
    zero_mem' := by simp
    add_mem' := fun a b i j => by simp [a i j,b i j]
    smul_mem' := fun c _ a i j => by simp [a i j] }
  have stableB : ∀ x ∈ W, B x ∈ W := by
    intro x hx i j
    rw [← End.mul_apply (B ^ j) B,← pow_succ]
    exact hx i _
  have shuffle (x : X) (hx : x ∈ W) : A (B x) = B (A x) := by
    have h := LinearMap.congr_fun e x
    have k : l x = 0 := by simpa using hx 0 0
    rw [LinearMap.sub_apply,LinearMap.smulRight_apply,k,zero_smul] at h
    exact sub_eq_zero.mp h
  have stableA : ∀ x ∈ W, A x ∈ W := by
    intro x hx i j
    have move : (B ^ j) (A x) = A ((B ^ j) x) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',End.mul_apply,End.mul_apply,ih]
        apply (shuffle _ _).symm
        intro a b
        rw [← End.mul_apply (B ^ b) (B ^ j),← pow_add]
        exact hx _ _
    rw [move,← End.mul_apply,← pow_succ]
    exact hx _ _
  have t := g W (trace_vanish e) stableA stableB
  exact fun x => shuffle x (t.ge Submodule.mem_top)

end Rank41.Nine

#print axioms Rank41.Nine.commutes

import DoubleFifth

/-! # Exact dimensions and surjectivity at a match -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {X : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    {S : Submodule ℂ (V →ₗ[ℂ] X)} {C : Submodule ℂ (X × X)} {a : V} {k l : ℕ}

theorem match_grow (z : ∀ f ∈ S, f a = 0 → f = 0) (h : k ≤ finrank ℂ (matchIn S C)) :
    k ≤ finrank ℂ C := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  rw [← match_stable z] at h
  exact h.trans (Submodule.finrank_mono match_into)

theorem match_top (z : ∀ f ∈ S, f a = 0 → f = 0) (h : k ≤ finrank ℂ (matchIn S C))
    (u : finrank ℂ C ≤ k) : (matchIn S C).map (both X a) = C := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  rw [← match_stable z] at h
  exact Submodule.eq_of_le_of_finrank_le match_into (u.trans h)

theorem match_exact (h : k+l ≤ finrank ℂ (matchIn S C)) (u : finrank ℂ C ≤ k)
    (v : finrank ℂ (centered (matchIn S C) a) ≤ l) :
    finrank ℂ C = k ∧ finrank ℂ (centered (matchIn S C) a) = l ∧
      (matchIn S C).map (both X a) = C := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  have m : finrank ℂ ((matchIn S C).map (both X a)) + finrank ℂ (centered (matchIn S C) a) =
      finrank ℂ (matchIn S C) := balance _ _
  have i := Submodule.finrank_mono (match_into (S := S) (C := C) (a := a))
  exact ⟨by omega,by omega,Submodule.eq_of_le_of_finrank_le match_into (by omega)⟩

namespace Chart
variable (d : Chart t)

theorem lower_four : 12 ≤ finrank ℂ d.fourthMatch := by
  let _ := tensor_finite (n := 40)
  let _ := finite_VHom (X := Tensor 40)
  let _ := finite_VHom (X := V →ₗ[ℂ] Tensor 40)
  exact match_grow (fun _ => d.fifth_zero) d.fifth_lower

theorem third_dim : finrank ℂ d.thirdMatch = 12 := by
  let _ := tensor_finite (n := 40)
  let _ := finite_VHom (X := Tensor 40)
  exact le_antisymm d.third_match_bound (match_grow (fun _ => d.fourth_zero) d.lower_four)

theorem lift_four :
    d.fourthMatch.map (both (V →ₗ[ℂ] Tensor 40) r.y) = d.thirdMatch := by
  let _ := tensor_finite (n := 40)
  let _ := finite_VHom (X := Tensor 40)
  exact match_top (fun _ => d.fourth_zero) d.lower_four d.third_match_bound

theorem third_exact : finrank ℂ d.secondMatch = 11 ∧
    finrank ℂ (centered d.thirdMatch r.y) = 1 ∧
    d.thirdMatch.map (both (Tensor 40) r.y) = d.secondMatch := by
  let _ := tensor_finite (n := 40)
  exact match_exact d.third_dim.ge d.second_bound
    ((covered_bound _ _ _ d.center_cover).trans d.core_bound)

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.third_dim
#print axioms Rank41.Ten.Chart.lift_four
#print axioms Rank41.Ten.Chart.third_exact

import PlainFull

/-! # Independent costs in a separating family of directions -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

namespace Pencil2
variable {X E Z D : Type}
    [AddCommGroup X] [Module ℂ X]
    [AddCommGroup E] [Module ℂ E]
    [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup D] [Module ℂ D]

theorem separate {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ D]
    (S : Submodule ℂ (D →ₗ[ℂ] Z)) {k : ℕ}
    (h : ∀ v : D, v ≠ 0 → ∃ b : D →ₗ[ℂ] ℂ, b v ≠ 0 ∧ k ≤ finrank ℂ (slice S b)) :
    finrank ℂ D * k ≤ finrank ℂ S := by
  by_cases p : 0 < finrank ℂ D
  · let : Nontrivial D := finrank_pos_iff.mp p
    obtain ⟨v,n⟩ := exists_ne (0 : D)
    obtain ⟨b,m,q⟩ := h v n
    have l : b ≠ 0 := fun z => m (by rw [z];rfl)
    have d := hyperplane l
    let Y := S.map ((LinearMap.ker b).subtype.lcomp ℂ Z)
    have a : finrank ℂ (LinearMap.ker b) * k ≤ finrank ℂ Y := by
      apply separate
      intro x t
      obtain ⟨c,j,g⟩ := h x.val (fun y => t (Subtype.ext y))
      refine ⟨c.domRestrict (LinearMap.ker b),j,g.trans (Submodule.finrank_mono ?_)⟩
      intro z w
      exact ⟨strip c z,w,rfl⟩
    rw [← d,add_mul,one_mul,← slice_size S l]
    exact Nat.add_le_add a q
  rw [Nat.eq_zero_of_not_pos p,zero_mul]
  exact Nat.zero_le _
termination_by finrank ℂ D
decreasing_by omega

namespace System
variable (s : System X E Z D) {e : E}

def Detects (e : E) := Function.Injective ((s.F.flip e).domRestrict s.W)

theorem detect_size [FiniteDimensional ℂ Z] (p : s.Detects e)
    {B : Submodule ℂ Z} (m : ∀ x ∈ s.W, s.F x e ∈ B) : finrank ℂ s.W ≤ finrank ℂ B := by
  have l : LinearMap.range ((s.F.flip e).domRestrict s.W) ≤ B := by
    rintro _ ⟨x,rfl⟩
    exact m _ x.property
  have k := Submodule.finrank_mono l
  rwa [LinearMap.finrank_range_of_inj p] at k

theorem detect_y [FiniteDimensional ℂ Z] (p : s.Detects e) : finrank ℂ s.W ≤ finrank ℂ s.Y :=
  s.detect_size p (fun _ m => spread_mem m _)

theorem independent_test [FiniteDimensional ℂ E] [FiniteDimensional ℂ X]
    (n : e ≠ 0) (p : s.Detects e) : ∃ f : E, s.Detects f ∧ ∀ c : ℂ, f ≠ c • e := by
  obtain ⟨u,h⟩ := another s.two e n
  obtain ⟨c,j⟩ := (Motion.keep_injective ((s.F.flip e).domRestrict s.W)
    ((s.F.flip u).domRestrict s.W) p).exists
  refine ⟨u - c • e,?_,fun a t => h (a+c) (by rw [add_smul,← t,sub_add_cancel])⟩
  unfold Detects
  rw [map_sub,map_smul]
  exact j

end System

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.separate
#print axioms Rank41.Twv.Pencil2.System.independent_test

import PolesMotion
import BinaryMap

/-! # A rectangular pencil with constant rank -/

noncomputable section
namespace Rank41.Poles
open Module Motion Extn Filter


variable {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]

abbrev scores (f : ℂ → X) := Submodule.span ℂ (Set.range f)

variable {u : ℂ → X} {v : X} {d : ℕ}

theorem leading_mem (r : Runs u d v) : v ∈ scores u :=
  (Submodule.Quotient.mk_eq_zero _).mp ((r.map (scores u).mkQ).vanishing
    (Eventually.of_forall fun t => (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span ⟨t,rfl⟩)))

variable [FiniteDimensional ℂ X]

theorem scores_bound (r : Runs u d v) : finrank ℂ (scores u) ≤ d + 1 := by
  induction r with
  | const x =>
    have e : scores (fun _ => x) ≤ Submodule.span ℂ {x} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_,rfl⟩
      exact Submodule.subset_span rfl
    exact (Submodule.finrank_mono e).trans (by simpa using finrank_span_le_card (R := ℂ) ({x} : Set X))
  | @succ x u d v h ih =>
    have l : scores (fun t => x + t • u t) ≤ Submodule.span ℂ {x} ⊔ scores u := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      exact Submodule.add_mem_sup (Submodule.subset_span (Set.mem_singleton _))
        ((scores u).smul_mem _ (Submodule.subset_span ⟨_,rfl⟩))
    have a := ((Submodule.finrank_mono l).trans
      ((Submodule.span ℂ {x}).finrank_add_le_finrank_add_finrank (scores u)))
    have b : finrank ℂ (Submodule.span ℂ {x}) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℂ) ({x} : Set X)
    omega

theorem contained_kernel {A : X →ₗ[ℂ] Y} {U : Submodule ℂ X}
    (h : finrank ℂ (LinearMap.ker A) = 1)
    {x : X} (mx : x ∈ U) (kx : A x = 0) (nx : x ≠ 0) :
    LinearMap.ker A ≤ U := by
  have e : Submodule.span ℂ {x} = LinearMap.ker A :=
    Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr kx)
      (by rw [h,finrank_span_singleton nx])
  exact e ▸ (Submodule.span_singleton_le_iff_mem _ _).mpr mx

theorem same_image {U : Submodule ℂ X} {A : X →ₗ[ℂ] Y}
    (h : finrank ℂ (LinearMap.ker A) = 1) (k : LinearMap.ker A ≤ U) :
    finrank ℂ (U.map A) + 1 = finrank ℂ U := by
  have e : (LinearMap.ker (A.domRestrict U)).map U.subtype = LinearMap.ker A := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx
    intro x hx
    exact ⟨⟨x,k hx⟩,hx,rfl⟩
  rw [← e,Submodule.finrank_map_subtype_eq] at h
  rw [← LinearMap.range_domRestrict,← h]
  exact (A.domRestrict U).finrank_range_add_finrank_ker

end Rank41.Poles

#print axioms Rank41.Poles.leading_mem
#print axioms Rank41.Poles.scores_bound
#print axioms Rank41.Poles.same_image


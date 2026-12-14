import QuintSpace

/-! # Annihilators supported on a prescribed set of active labels -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


theorem patch {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (f : X →ₗ[ℂ] Words 40) {I : Finset (Fin 40)} (a : ∀ i ∈ I, i ∉ r.I) :
    ∃ D ≤ orth r (LinearMap.range f), Located D I ∧
      I.card ≤ rk ((coordinateMap I).comp f) + finrank ℂ D := by
  let p := (f.lcomp ℂ ℂ).comp (dotProductBilin ℂ ℂ)
  let U := supportedOff Iᶜ
  let d := p.domRestrict U
  let g := (coordinateMap I).comp f
  have l : rk d ≤ rk g := by
    have y := g.finrank_range_add_finrank_ker
    have k : ∀ w, LinearMap.ker g ≤ LinearMap.ker (d w) := by
      intro w x m
      change w.val ⬝ᵥ f x = 0
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : i ∈ I
      · exact mul_eq_zero_of_right _ (congrFun (LinearMap.mem_ker.mp m) (⟨i,h⟩ : ↥I))
      exact mul_eq_zero_of_left
        ((Rank41.off_iff _ _).mp w.property i (Finset.mem_compl.mpr h)) _
    have z := rk_vanish d _ k
    rw [finrank_self,mul_one] at z
    unfold rk at *
    omega
  let D := U ⊓ LinearMap.ker p
  have loc : Located D I := fun w m i h =>
    (Rank41.off_iff _ _).mp m.1 i (Finset.mem_compl.mpr h)
  refine ⟨D,?_,loc,?_⟩
  · intro w m
    apply orth_iff.mpr
    refine ⟨(Rank41.off_iff _ _).mpr (fun i h => loc w m i (fun u => a i u h)),?_⟩
    rintro _ ⟨x,rfl⟩
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp m.2) x
  have v := Twv.balance U p
  rw [← LinearMap.range_domRestrict] at v
  have u := dim_off Iᶜ
  rw [Finset.card_compl,Fintype.card_fin] at u
  change 40 - I.card + finrank ℂ U = 40 at u
  change rk d + finrank ℂ D = finrank ℂ U at v
  change I.card ≤ rk g + _
  have b : I.card ≤ 40 := (Finset.card_le_univ I).trans_eq (Fintype.card_fin _)
  omega

theorem disjoint {c t : ℂ} (r : Radial 40) (h : c ≠ t) : Disjoint (r.cohort c) (r.cohort t) :=
  Finset.disjoint_left.mpr fun _ i j => h ((r.cohort_mem.mp i).2.symm.trans (r.cohort_mem.mp j).2)

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.patch
#print axioms Rank41.Radial.Quint.disjoint

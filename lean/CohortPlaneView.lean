import CohortPlaneIncidence

/-! # The image of a constrained plane under the surviving matrices -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


variable {F : Square ℂ (Fin 40)} {s : Finset (Fin 40)} {D E : Submodule ℂ V}
  {z : V}

def remainingAt (F : Square ℂ (Fin 40)) (s : Finset (Fin 40)) (z : V) :=
  firstZero F s ⊓ LinearMap.ker (atCol z)

def imageOn (A : Submodule ℂ Mat4) (D : Submodule ℂ V) : Submodule ℂ V :=
  Submodule.span ℂ {y | ∃ M ∈ A, ∃ v ∈ D, M *ᵥ v = y}

theorem image_mem {A : Submodule ℂ Mat4} {M : Mat4} (p : M ∈ A) {v : V} (h : v ∈ D) :
    M *ᵥ v ∈ imageOn A D := Submodule.subset_span ⟨M,p,v,h,rfl⟩

theorem image_le {A : Submodule ℂ Mat4} (h : ∀ M ∈ A, ∀ v ∈ D, M *ᵥ v ∈ E) :
    imageOn A D ≤ E := by
  apply Submodule.span_le.mpr
  rintro _ ⟨M,u,v,a,rfl⟩
  exact h M u v a

theorem quiet_le (F : Square ℂ (Fin 40)) (s : Finset (Fin 40)) (a : z ∈ D) :
    quiet F s D ≤ remainingAt F s z := fun _ h => ⟨h.1,vanishOn_iff.mp h.2 _ a⟩

theorem Heavy.view (p : Heavy F s D) (a : z ∈ D) (n : z ≠ 0) :
    finrank ℂ (imageOn (remainingAt F s z) D) + 4 ≤ finrank ℂ (remainingAt F s z) := by
  let A := remainingAt F s z
  have l : ¬ D ≤ ray z := by
    intro k
    have u := Submodule.finrank_mono k
    rw [ray,finrank_span_singleton n,show finrank ℂ D = 2 from p.plane] at u
    contradiction
  obtain ⟨x,m,u⟩ := SetLike.not_le_iff_exists.mp l
  have e : ray z ⊔ ray x = D := by
    have c : ray z < ray z ⊔ ray x := lt_of_le_not_ge le_sup_left (fun k =>
      u ((sup_le_iff.mp k).2 (Submodule.mem_span_singleton_self _)))
    have w := Submodule.finrank_lt_finrank_of_lt c
    rw [ray,finrank_span_singleton n] at w
    exact Submodule.eq_of_le_of_finrank_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr a)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr m)) ((show finrank ℂ D = 2 from p.plane).le.trans w)
  have b : imageOn A D ≤ A.map (atCol x) := by
    apply image_le
    intro M t v j
    obtain ⟨y,k,r,g,rfl⟩ := Submodule.mem_sup.mp (e.ge j)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp k
    obtain ⟨f,rfl⟩ := Submodule.mem_span_singleton.mp g
    rw [mulVec_add,mulVec_smul,mulVec_smul,show M *ᵥ z = 0 from t.2,smul_zero,zero_add]
    exact (A.map (atCol x)).smul_mem _ ⟨M,t,rfl⟩
  have k : quiet F s D ≤ A ⊓ LinearMap.ker (atCol x) :=
    fun _ h => ⟨quiet_le F s a h,vanishOn_iff.mp h.2 _ m⟩
  exact (Nat.add_le_add (Submodule.finrank_mono b)
    (p.four.trans (Submodule.finrank_mono k))).trans (Twv.balance _ _).le

end Rank41.Ten

#print axioms Rank41.Ten.Heavy.view

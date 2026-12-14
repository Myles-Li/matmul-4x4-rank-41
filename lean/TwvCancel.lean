import TwvRectangle

/-! # Cancellation away from an already reserved set -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


theorem delete_outside {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (S : Finset (Fin 40)) (a : Fin 40 → X →ₗ[ℂ] ℂ) (b : Fin 40 → Y →ₗ[ℂ] ℂ)
    (sep : ∀ y, (∀ i ∉ S, b i y = 0) → y = 0) :
    ∃ (T : Finset (Fin 40)) (C : X →ₗ[ℂ] Y), Disjoint T S ∧ T.card = finrank ℂ Y ∧
      ∀ i ∈ T, ∀ x, a i x + b i (C x) = 0 := by
  obtain ⟨p,C,h⟩ := ReadSubstitution.cancel_reads
    (fun i : ↥(Sᶜ) => a i) (fun i : ↥(Sᶜ) => b i) (fun y v =>
      sep y (fun i k => v ⟨i,Finset.mem_compl.mpr k⟩))
  let f := p.trans (Function.Embedding.subtype (fun i => i ∈ Sᶜ))
  refine ⟨Finset.univ.map f,C,Finset.disjoint_left.mpr ?_,by simp,?_⟩
  · intro i m
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp m
    exact Finset.mem_compl.mp (p j).property
  intro i m x
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp m
  exact h x j

theorem clear_right {Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (f : Y →ₗ[ℂ] Words 40) (sep : ∀ y, (∀ i ∉ r.I, f y i = 0) → y = 0) :
    ∃ (S : Finset (Fin 40)) (Q : Mat4 →ₗ[ℂ] Words 40),
      Disjoint S r.I ∧ S.card = finrank ℂ Y ∧ (∀ i ∈ S, ∀ B, Q B i = 0) ∧
      ∀ B, ∃ y, Q B = rightData r B + f y := by
  obtain ⟨S,C,d,c,z⟩ := delete_outside r.I r.F.right
    (fun i => (LinearMap.proj i).comp f) sep
  exact ⟨S,rightData r + f.comp C,d,c,z,fun B => ⟨C B,rfl⟩⟩

end Rank41.Twv

#print axioms Rank41.Twv.clear_right
#print axioms Rank41.Twv.delete_outside

import CohortPlaneLimit

/-! # Two heavily constrained planes must intersect -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


variable {F : Square ℂ (Fin 40)} {s : Finset (Fin 40)} {D E : Submodule ℂ V}

def vanishOn (D : Submodule ℂ V) : Submodule ℂ Mat4 :=
  ⨅ x : D, LinearMap.ker (atCol x.val)

theorem vanishOn_iff {M : Mat4} : M ∈ vanishOn D ↔ ∀ v ∈ D, M *ᵥ v = 0 := by
  rw [vanishOn,Submodule.mem_iInf]
  exact ⟨fun h v k => h ⟨v,k⟩,fun h x => h _ x.property⟩

def quiet (F : Square ℂ (Fin 40)) (s : Finset (Fin 40)) (D : Submodule ℂ V) :=
  firstZero F s ⊓ vanishOn D

structure Heavy (F : Square ℂ (Fin 40)) (s : Finset (Fin 40)) (D : Submodule ℂ V) : Prop where
  plane : Plane.Two D
  four : 4 ≤ finrank ℂ (quiet F s D)
  six : freeInputs F sᶜ = ⊥ → 6 ≤ finrank ℂ (quiet F s D)

theorem Budget.small (b : Budget F s) (h : Correct F) (p : freeInputs F sᶜ ≠ ⊥) :
    finrank ℂ (firstZero F s) ≤ 6 := by
  obtain ⟨B,k,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p
  obtain ⟨v,t⟩ : ∃ v : V, B *ᵥ v ≠ 0 := by
    by_contra! e
    exact n (Matrix.mulVec_injective (funext fun v => (e v).trans (zero_mulVec v).symm))
  apply (b.limit h t le_rfl _).1
  intro M l
  change M *ᵥ (B *ᵥ v) = 0
  have j : send F M B = 0 := by
    funext i
    rw [send_apply]
    by_cases a : i ∈ s
    · rw [l i a,zero_mul];rfl
    rw [k i (Finset.mem_compl.mpr a),mul_zero];rfl
  rw [mulVec_mulVec,← recover _ h,j,map_zero,zero_mulVec]

theorem Heavy.meet (b : Budget F s) (h : Correct F) (p : Heavy F s D) (q : Heavy F s E) :
    ¬ Disjoint D E := by
  have dim : finrank ℂ (firstZero F s) < finrank ℂ (quiet F s D) + finrank ℂ (quiet F s E) := by
    by_cases a : freeInputs F sᶜ = ⊥
    · exact (b.ten h).trans_lt ((by decide : 10 < 6 + 6).trans_le (Nat.add_le_add (p.six a) (q.six a)))
    exact (b.small h a).trans_lt ((by decide : 6 < 4 + 4).trans_le (Nat.add_le_add p.four q.four))
  obtain ⟨M,u,v,n⟩ := cross_nonzero inf_le_left inf_le_left dim
  intro l
  have a := Submodule.finrank_sup_add_finrank_inf_eq D E
  rw [disjoint_iff.mp l,finrank_bot,show finrank ℂ D = 2 from p.plane,
    show finrank ℂ E = 2 from q.plane] at a
  have e : D ⊔ E = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dimV];omega)
  have k : D ⊔ E ≤ LinearMap.ker M.mulVecLin := sup_le
    (fun _ i => vanishOn_iff.mp u.2 _ i) (fun _ i => vanishOn_iff.mp v.2 _ i)
  exact n (Matrix.mulVec_injective (funext fun x =>
    (show M *ᵥ x = 0 from k (e.ge Submodule.mem_top)).trans (zero_mulVec x).symm))

end Rank41.Ten

#print axioms Rank41.Ten.Budget.small
#print axioms Rank41.Ten.Heavy.meet

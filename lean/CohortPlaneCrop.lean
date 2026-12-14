import CohortPlaneCost

/-! # Counting the matrices on a prescribed kernel line -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


variable {F : Square ℂ (Fin 40)} {s : Finset (Fin 40)}

def firstZero (F : Square ℂ (Fin 40)) (s : Finset (Fin 40)) : Submodule ℂ Mat4 where
  carrier := {M | ∀ i ∈ s, F.left i M = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun ha hb i hi => by rw [map_add,ha i hi,hb i hi,add_zero]
  smul_mem' := fun c _ ha i hi => by rw [map_smul,ha i hi,smul_zero]

def Budget (F : Square ℂ (Fin 40)) (s : Finset (Fin 40)) :=
  16 + finrank ℂ (freeInputs F sᶜ) ≤ s.card

theorem Budget.crop (b : Budget F s) (h : Correct F) {z : V} (n : z ≠ 0) :
    ∃ (a : ℕ) (G : Square ℂ (Fin a)), a ≤ 20 ∧ Inherited F.transpose G ∧
      CorrectOn G (isolated F.transpose (perp z) s) := by
  obtain ⟨a,G,e,c,t⟩ := Restriction.crop (transpose_correct h) (perp z) s
  refine ⟨a,G,?_,t,c⟩
  rw [double_flip] at e
  have l : isolated F (ann (perp z)) sᶜ ≤ freeInputs F sᶜ :=
    fun M p => ((isolated_iff _ _ _ M).mp p).2
  have j := Submodule.finrank_mono l
  have d := ann_dim (perp z)
  rw [perp_dim n] at d
  have p := isolated_dim F (ann (perp z)) sᶜ
  have q := s.card_compl_add_card
  rw [Fintype.card_fin] at q
  unfold Budget at b
  omega

theorem transpose_in {W : Submodule ℂ Mat4} {z : V} (k : W ≤ firstZero F s)
    (l : W ≤ LinearMap.ker (atCol z)) :
    W.map trMat ≤ isolated F.transpose (perp z) s := by
  rintro _ ⟨M,p,rfl⟩
  apply (isolated_iff _ _ _ _).mpr
  constructor
  · intro v
    change z ⬝ᵥ (M.transpose *ᵥ v) = 0
    rw [mulVec_transpose,dotProduct_comm,← dotProduct_mulVec,
      show M *ᵥ z = 0 from l p,dotProduct_zero]
  intro i a
  change F.left i M.transpose.transpose = 0
  rw [transpose_transpose]
  exact k p i a

end Rank41.Ten

#print axioms Rank41.Ten.Budget.crop
#print axioms Rank41.Ten.transpose_in

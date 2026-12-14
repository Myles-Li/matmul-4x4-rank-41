import PlaneInputs
import ReflectSquare

/-! # Caps on plane and hyperplane supports -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


theorem embed_two (D : Submodule ℂ V) (dim : 2 ≤ finrank ℂ D) :
    ∃ (L : Mat ℂ 2 4) (J : Mat ℂ 4 2), L * J = 1 ∧
      ∀ B : Mat ℂ 2 4, J * B ∈ columnsIn D := by
  obtain ⟨f,hf⟩ : ∃ f : (Fin 2 → ℂ) →ₗ[ℂ] D, Function.Injective f := by
    rcases dim.eq_or_lt with eq | lt
    · let g : (Fin 2 → ℂ) ≃ₗ[ℂ] D := LinearEquiv.ofFinrankEq _ _ (by
        rw [finrank_pi,Fintype.card_fin,eq])
      exact ⟨g.toLinearMap,g.injective⟩
    apply Module.Free.exists_linearMap_injective_of_rank_lt
    rw [← finrank_eq_rank,← finrank_eq_rank,finrank_pi,Fintype.card_fin]
    exact_mod_cast lt
  let j := D.subtype.comp f
  have inj : Function.Injective j := fun _ _ h => hf (Subtype.ext h)
  obtain ⟨L,hL⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨L.toMatrix',j.toMatrix',?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp,hL,LinearMap.toMatrix'_id]
  · intro B v
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec]
    exact (f _).property

variable {ι : Type} [Fintype ι] (F : Square ℂ ι) (D : Submodule ℂ V)

theorem inner_cost (h : CorrectOn F (columnsIn D)) (dim : 2 ≤ finrank ℂ D) :
    26 ≤ Fintype.card ι := by
  obtain ⟨L,J,id,im⟩ := embed_two D dim
  let P : InputPair ℂ 4 2 4 4 := InputPair.ofRetraction L J id
  let G : Formula ℂ 4 2 4 ι := ⟨fun i => (F.left i).comp P.left,
    fun i => (F.right i).comp P.right,F.output⟩
  apply RectangularRank26.length_at_least_26 (G.reindex (Fintype.equivFin _).symm)
  intro M B
  rw [Formula.eval_reindex]
  exact (h _ (im B) (P.left M)).trans (P.product M B)

section
variable [DecidableEq ι]

theorem after_erasing (h : Correct F) (s : Finset ι) :
    CorrectOn (retain F s) (isolated F D sᶜ) := by
  intro B hb M
  exact retain_eval F h s M B fun i hi =>
    Or.inr (((isolated_iff _ _ _ B).mp hb).2 i (Finset.mem_compl.mpr hi))

theorem plane_cap (h : Correct F) (size : Fintype.card ι ≤ 40) (s : Finset ι)
    (d : finrank ℂ D = 2) (supp : ∀ i ∈ s, rowSpace (first F i) ≤ D) : s.card ≤ 8 := by
  by_contra! big
  obtain ⟨t,ts,c⟩ := Finset.exists_subset_card_eq (show 9 ≤ s.card from big)
  have u := support_deletion F D tᶜ h
    (fun i hi => supp i (ts (Finset.notMem_compl.mp hi))) (k := 2) (by rw [d]) min_two
  have g := isolated_dim F D tᶜ
  have x := t.card_compl_add_card
  rw [d] at g
  have dim : 3 ≤ finrank ℂ (isolated F D tᶜ) := by omega
  have b := plane_input_cost _ D _ (after_erasing F D h t) d
    (fun B hb => ((isolated_iff _ _ _ B).mp hb).1) dim
  rw [Fintype.card_coe,c] at b
  omega

theorem hyperplane_cap (h : Correct F) (size : Fintype.card ι ≤ 40) (s : Finset ι)
    (d : finrank ℂ D = 3) (supp : ∀ i ∈ s, rowSpace (first F i) ≤ D) : s.card ≤ 23 := by
  by_contra! big
  obtain ⟨t,ts,c⟩ := Finset.exists_subset_card_eq (show 24 ≤ s.card from big)
  have u := support_deletion F D tᶜ h
    (fun i hi => supp i (ts (Finset.notMem_compl.mp hi))) (k := 1) (by rw [d]) min_one
  have g := isolated_dim F D tᶜ
  have x := t.card_compl_add_card
  rw [d] at g
  have dim : 12 ≤ finrank ℂ (isolated F D tᶜ) := by omega
  have eq : isolated F D tᶜ = columnsIn D := by
    apply Submodule.eq_of_le_of_finrank_le (fun B hb => ((isolated_iff _ _ _ B).mp hb).1)
    rw [columns_dim,d]
    exact dim
  have a := after_erasing F D h t
  rw [eq] at a
  have b := inner_cost _ D a (by omega)
  rw [Fintype.card_coe,c] at b
  omega

end

end Rank41

#print axioms Rank41.plane_cap
#print axioms Rank41.hyperplane_cap

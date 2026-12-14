import TenInputs
import InnerThirtyOne

/-! # Support bounds near the full inner-three rectangle -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {G : Square ℂ ι} {D : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y : V}

theorem restrict_one (c : CorrectOn G T) (i : ι) :
    ∃ (s : Finset ι) (U : Submodule ℂ Mat4), CorrectOn (retain G s) U ∧
      U ≤ T ∧ finrank ℂ T ≤ finrank ℂ U + 1 ∧ s.card + 1 = Fintype.card ι := by
  classical
  let s := Finset.univ.erase i
  let U := T ⊓ LinearMap.ker (G.right i)
  refine ⟨s,U,?_,inf_le_left,?_,?_⟩
  · intro B b M
    let f := fun j => (G.left j M * G.right j B) • G.output j
    have sub : ∀ j, f j ≠ 0 → j ∈ s := by
      intro j hj
      by_contra n
      have e : j = i := by simpa [s] using n
      subst j
      exact hj (by unfold f; rw [show G.right i B = 0 from b.2,mul_zero,zero_smul])
    exact ((Finset.sum_subtype s (fun _ => Iff.rfl) f).symm.trans
      (Fintype.sum_subset sub)).trans (c B b.1 M)
  · let f := (G.right i).domRestrict T
    have sub : (LinearMap.ker f).map T.subtype ≤ U := by
      rintro _ ⟨v,h,rfl⟩
      exact ⟨v.property,h⟩
    have b := Submodule.finrank_mono sub
    rw [Submodule.finrank_map_subtype_eq] at b
    have m := (Submodule.finrank_le (LinearMap.range f)).trans (finrank_self ℂ).le
    rw [add_comm]
    exact f.finrank_range_add_finrank_ker.symm.le.trans (Nat.add_le_add m b)
  · exact (Finset.card_erase_add_one (Finset.mem_univ i)).trans Finset.card_univ

theorem eleven_cost (c : CorrectOn G T) (d : finrank ℂ D = 3) (col : T ≤ columnsIn D)
    (t : 11 ≤ finrank ℂ T) : 29 ≤ Fintype.card ι := by
  have low := ten_cost c d col (by omega)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((by decide : 0 < 28).trans_le low)
  obtain ⟨s,U,h,l,b,e⟩ := restrict_one c i
  have w := ten_cost h d (l.trans col)
    ((show ∀ u v : ℕ, 11 ≤ u → u ≤ v+1 → 10 ≤ v by intros; omega) _ _ t b)
  rw [Fintype.card_coe] at w
  omega

theorem twelve_cost (c : CorrectOn G T) (d : finrank ℂ D = 3) (col : T ≤ columnsIn D)
    (t : 12 ≤ finrank ℂ T) : 31 ≤ Fintype.card ι := by
  have low := eleven_cost c d col (by omega)
  have atLeast : 30 ≤ Fintype.card ι := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((by decide : 0 < 29).trans_le low)
    obtain ⟨s,U,h,l,b,e⟩ := restrict_one c i
    have w := eleven_cost h d (l.trans col)
      ((show ∀ u v : ℕ, 12 ≤ u → u ≤ v+1 → 11 ≤ v by intros; omega) _ _ t b)
    rw [Fintype.card_coe] at w
    omega
  by_contra! small
  let e : ι ≃ Fin 30 := Fintype.equivFinOfCardEq (by omega)
  have w := Submodule.eq_of_le_of_finrank_le col (by rw [columns_dim,d]; exact t)
  rw [w] at c
  apply Three.no_thirty
  refine ⟨G.reindex e.symm,D,d,fun B b M => ?_⟩
  rw [Formula.eval_reindex,c B b]

end Rank41.Restriction

#print axioms Rank41.Restriction.twelve_cost
#print axioms Rank41.Restriction.eleven_cost

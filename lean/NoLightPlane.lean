import LineBudget

/-! # Detecting a plane of single-column first inputs costs three independent reads -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem smaller_mask {s t : Finset ι} (ts : t ⊆ s) (F : Square ℂ ι) (D : Submodule ℂ V) :
    rk (visible F D t) ≤ rk (visible F D s) := by
  apply rk_mono
  intro B z
  funext i
  exact congrFun z ⟨i,ts i.property⟩

theorem no_light_plane (h : Correct F) (n : Fintype.card ι ≤ 40) (s : Finset ι)
    {v : V} (nv : v ≠ 0) (p : finrank ℂ H = 2)
    (supp : ∀ i ∉ s, ∀ u ∈ H, F.left i (vecMulVec u v) = 0) :
    3 ≤ rk (visible F (perp v) s) := by
  classical
  by_contra! small
  let t := s.filter (fun i => ∃ u ∈ H, F.left i (vecMulVec u v) ≠ 0)
  have ts : t ⊆ s := Finset.filter_subset _ _
  have ctrl (i) (hi : i ∉ t) (u) (hu : u ∈ H) : F.left i (vecMulVec u v) = 0 := by
    by_cases a : i ∈ s
    · exact by_contradiction fun e => hi (Finset.mem_filter.mpr ⟨a,u,hu,e⟩)
    exact supp i a u hu
  let L (i : ι) := LinearMap.ker ((evalCol (F.left i) v).domRestrict H)
  obtain ⟨u,_,g⟩ := general_vector (show 0 < finrank ℂ H by omega) L
  have live (i) (hi : i ∈ t) : F.left i (vecMulVec u.val v) ≠ 0 := by
    obtain ⟨x,hx,ne⟩ := (Finset.mem_filter.mp hi).2
    intro z
    exact ne (show (⟨x,hx⟩ : H) ∈ L i from (g i z).symm ▸ Submodule.mem_top)
  have bound := line_budget h n t (perp_dim nv)
    ((smaller_mask ts F (perp v)).trans (Nat.le_of_lt_succ small))
  have a := slice_outputs h nv t ctrl
  have b := slice_zeros h t (fun i hi => ctrl i hi _ u.property) live
  have l := Submodule.finrank_mono a
  have dim : finrank ℂ (columnsIn H) = 8 := by rw [columns_dim,p]
  have eq := Submodule.eq_of_le_of_finrank_le a (by
    rw [dim]
    exact (show ∀ a b c : ℕ, a+b ≤ c → c ≤ 8+b → a ≤ 8 by intros; omega) _ _ _ b bound.1)
  have cap := original_plane h n t p (by
    intro i hi
    apply eq.ge
    exact ⟨Pi.single (⟨i,hi⟩ : ↥t) 1,by simp [out,retain,Pi.single_apply]⟩)
  rw [dim] at l
  exact (show ∀ a b c : ℕ, 8 ≤ a → a+b ≤ c → c ≤ 8 → (b = 0 → c ≤ 7) → False
    by intros; omega) _ _ _ l b cap bound.2

end Rank41.Restriction

#print axioms Rank41.Restriction.no_light_plane

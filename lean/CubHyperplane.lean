import CubSpin

/-! # A proper supporting hyperplane must carry the full four rows -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Square ℂ ι}
    {D : Submodule ℂ V} {v : V} {s : Finset ι}

theorem Essential.not_two (e : Essential F s v) (h : Correct F)
    (n : Fintype.card ι = 40)
    (t : ∀ x ∈ perp v, 3 ≤ finrank ℂ (fiber (freeInputs F s) x))
    (k : finrank ℂ (directions F s v) = 2) : False := by
  have y := (e.price h n.le (fun x hx => (by decide : 2 ≤ 3).trans (t _ hx))
    (Or.inl k)).2.1 k
  obtain ⟨a,L,c,b,i⟩ := crop_retained h (perp v) s
  have p := perp_dim e.nz
  have j := isolated_dim F.transpose (ann (perp v)) sᶜ
  have w := ann_dim (perp v)
  rw [p] at w
  rw [show finrank ℂ (ann (perp v)) = 1 by omega] at j
  have eq : finrank ℂ (isolated F.transpose (ann (perp v)) sᶜ) = 2 :=
    (directions_dim F s e.nz).trans k
  have u := s.card_compl_add_card
  obtain ⟨j0,U,sub,r,rank⟩ := original_retained _ i
  obtain ⟨lo,info⟩ := twenty_five h n.le j0 b (iso_le _ _ _) p
    (fun x hx => (t _ hx).trans (Submodule.finrank_mono (restricted_fiber s F x hx)))
  have same : Fintype.card (Fin a) = 25 := by
    rw [Fintype.card_fin] at lo ⊢
    omega
  obtain ⟨size,rk0⟩ := info same.le
  have cap := support_spread h n.le e.nz (s := s) (by omega)
    size U sub (r.trans same) (by omega)
    (fun x hx w hw => ((isolated_iff _ _ _ _).mp
      (projected_block b (D := perp v) (m := 3)
        (fun z hz => (t _ hz).trans (Submodule.finrank_mono (restricted_fiber s F z hz)))
        size.le x hx w hw)).2)
  have count := U.card_compl_add_card
  omega

theorem hyperplane_rows (h : Correct F) (n : Fintype.card ι = 40)
    (p : finrank ℂ D = 3) {e : ℕ} (lo : 2 ≤ e) (hi : e ≤ 4)
    (t : ∀ x ∈ D, e ≤ finrank ℂ (fiber (freeInputs F s) x))
    (k : 5 = finrank ℂ (other F D s) + e) : e = 4 := by
  have a := ann_dim D
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show ann D ≠ ⊥ from fun z => by rw [z,finrank_bot] at a; omega)
  have eq : D = perp v := Submodule.eq_of_le_of_finrank_le (fun _ hx => ann_iff.mp hv _ hx)
    ((perp_dim nv).le.trans p.ge)
  rw [eq,directions_dim F s nv] at k
  obtain ⟨j,u,m,r⟩ := essential_subset (F := F) nv s
  rw [eq] at t
  rw [← r] at k
  have f (x) (hx : x ∈ perp v) : e ≤ finrank ℂ (fiber (freeInputs F j) x) :=
    (t x hx).trans (Submodule.finrank_mono
      (show fiber (freeInputs F s) x ≤ fiber (freeInputs F j) x from fun _ g _ i => g _ (u i)))
  by_cases b : e = 2
  · exact (m.not_three h n.le (fun x hx => b.ge.trans (f x hx)) (by omega)).elim
  by_cases d : e = 3
  · exact (m.not_two h n (fun x hx => d.ge.trans (f x hx)) (by omega)).elim
  omega

theorem support_full (h : Correct F) (n : Fintype.card ι = 40)
    (p : finrank ℂ (ground F s) = 3) {e : ℕ} (lo : 2 ≤ e) (hi : e ≤ 4)
    (t : ∀ x ∈ ground F s, e ≤ finrank ℂ (fiber (freeInputs F s) x))
    (k : 5 ≤ finrank ℂ (opposite F s) + e) :
    e = 4 ∧ finrank ℂ (opposite F s) = 1 ∧ freeInputs F s = columnsIn (ground F s) := by
  have m : 5 = finrank ℂ (opposite F s) + e := by
    by_contra bad
    obtain ⟨P,l,d⟩ := subplane (H := ground F s) (by rw [p]; decide)
    have q (x) (hx : x ∈ P) : e ≤ finrank ℂ (fiber (sectionAt (freeInputs F s) P) x) :=
      (t _ (l hx)).trans (Submodule.finrank_mono
        (show fiber (freeInputs F s) x ≤ fiber (sectionAt (freeInputs F s) P) x from
          fun _ g => ⟨g,outer_columns hx _⟩))
    have z : 6 ≤ finrank ℂ (opposite F s) + e := by omega
    exact Three.no_thirty (third_info h n.le s p d l lo hi (family_columns d q) z).2.2
  have b := hyperplane_rows h n p lo hi t m
  have u := family_hyper p t
  exact ⟨b,by omega,Submodule.eq_of_le_of_finrank_le (all_columns _)
    (by rw [columns_dim,p]; omega)⟩

end Rank41.Cub

#print axioms Rank41.Cub.Essential.not_two
#print axioms Rank41.Cub.support_full

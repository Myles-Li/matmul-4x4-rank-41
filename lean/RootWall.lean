import RootRead

/-! # A repeated root would force a plane of tests in one group -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


variable {K : End ℂ V} {v w : V} {c : ℂ}

theorem root_wall (g : r.Covered) (f : r.H = ⊤) (k : r.RowAction K)
    (v0 : K v = c • v) (w0 : K w = c • w) (nw : w ∉ ray v) :
    shadow r.F (r.groupAt c) ≤
      LinearMap.range ((r.onTest w).domRestrict (LinearMap.ker (r.onTest v))) := by
  intro u hu
  let D := LinearMap.range ((r.onTest v).prod (r.onTest w))
  suffices h : ((0 : V),u) ∈ D by
    obtain ⟨x,hx⟩ := h
    exact ⟨⟨x,congrArg Prod.fst hx⟩,congrArg Prod.snd hx⟩
  by_contra bad
  obtain ⟨L,z,y⟩ := Submodule.exists_le_ker_of_notMem bad
  obtain ⟨a,ha⟩ := dot_form (L.comp (LinearMap.inl ℂ V V))
  obtain ⟨b,hb⟩ := dot_form (L.comp (LinearMap.inr ℂ V V))
  have eq (s t : V) : L (s,t) = a ⬝ᵥ s + b ⬝ᵥ t := by
    rw [dotProduct_comm a,dotProduct_comm b,← ha,← hb,LinearMap.comp_apply,
      LinearMap.comp_apply,← map_add]
    simp
  have test : vecMulVec a v + vecMulVec b w ∈ r.nodes c := by
    intro i hi
    rw [map_add,pairing_outer,pairing_outer,← eq]
    exact y (r.action_pair g f k v0 w0 hi)
  have t := hu _ test
  rw [vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,add_eq_zero_iff_eq_neg] at t
  apply z
  rw [eq,dotProduct_zero,zero_add,dotProduct_comm]
  by_contra nz
  apply nw
  exact ((ray v).smul_mem_iff nz).mp (neg_mem_iff.mp (show -((u ⬝ᵥ b) • w) ∈ ray v by
    rw [← t]; exact (ray v).smul_mem _ (in_ray v)))

theorem roots_simple (g : r.Covered) (f : r.H = ⊤) (k : r.RowAction K)
    (p : r.ThinNodes) (d : finrank ℂ r.J ≤ finrank ℂ r.E + 2) (sm : Smooth r.F r.y)
    (b : r.BroadColumns ∨ 7 ≤ finrank ℂ r.pairSpace) (c : ℂ) :
    3 ≤ rk (shiftEnd K c) := by
  rcases b with b|b
  · by_contra! low
    let S := LinearMap.ker (shiftEnd K c)
    have m : 2 ≤ finrank ℂ S := by
      have x := (shiftEnd K c).finrank_range_add_finrank_ker
      rw [dimV] at x
      unfold S
      unfold rk at low
      omega
    obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show S ≠ ⊥ from fun e => by rw [e,finrank_bot] at m; omega)
    obtain ⟨w,hw,nw⟩ := away m nv
    have v0 : K v = c • v := sub_eq_zero.mp hv
    have w0 : K w = c • w := sub_eq_zero.mp hw
    have a := r.test_three g f k p v0 nv
    have t := ((r.moving_node sm b c).big r.correct).trans
      (Submodule.finrank_mono (r.root_wall g f k v0 w0 nw))
    have e := r.root_pair_limit k v0 w0
    rw [rank_pair] at e
    exact (show ∀ x y u w : ℕ, 3 ≤ x → 2 ≤ y → x+y+u ≤ w+2 → w ≤ u+2 → False
      by intros; omega) _ _ _ _ a t e d
  exact r.action_large k b c

end Rank41.Radial

#print axioms Rank41.Radial.roots_simple

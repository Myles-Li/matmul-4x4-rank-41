import ColPrice

/-! # Projecting the outputs away from a common row -/

noncomputable section
namespace Rank41.Column
open Module Matrix Rank41.Incidence

open Restriction Pencil Radial

open CoefficientRankSum RectangularCompletion
open Rank41.Cub
variable {F : Square ℂ (Fin 40)} {z h : V} {s : Finset (Fin 40)} {K : Submodule ℂ Mat4}


theorem Cut.output_count (k : Cut F K s z) (hh : h ≠ 0) :
    let q := rk (visible (turn F) (perp h) s)
    let d := finrank ℂ (directions (turn F) s h)
    d ≤ 1 ∧ (q ≤ 1 → s.card ≤ 7 + d) ∧ (q = 0 → s.card ≤ 5 + d) := by
  have one := (Submodule.finrank_mono (k.one hh)).trans (finrank_span_singleton k.nz).le
  obtain ⟨u,G,q,c,_⟩ := crop (turn_correct k.correct) (perp h) s
  have d := perp_dim hh
  have a := ann_dim (perp h)
  rw [d] at a
  have o := isolated_dim (turn F).transpose (ann (perp h)) sᶜ
  have y := s.card_compl_add_card
  rw [Fintype.card_fin] at y
  change _ + finrank ℂ (other (turn F) (perp h) s) = _ at o
  rw [directions_dim _ _ hh] at o
  have w := isolated_dim (turn F) (perp h) s
  rw [d] at w
  have t := eleven_cost c d (iso_le _ _ _)
  have v := twelve_cost c d (iso_le _ _ _)
  rw [Fintype.card_fin] at t v
  dsimp only
  omega

theorem price_rank (hh : h ≠ 0) (U : Submodule ℂ Mat4)
    (p : rowLine h ≤ U) (q : ∀ i ∈ s, F.output i ∈ U) :
    rk (visible (turn F) (perp h) s) + 4 ≤ finrank ℂ U := by
  let L := (projectOut (perp h)).domRestrict U
  have v : rk (visible (turn F) (perp h) s) ≤ rk L := by
    apply read_dimension (LinearMap.range L)
    intro i
    exact ⟨⟨_,q _ i.property⟩,rfl⟩
  have t : rowLine h ≤ (LinearMap.ker L).map U.subtype := by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨_,p (rowLine_mem x h)⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro B
    change pairing (vecMulVec x h) B.val.transpose = 0
    rw [pairing_swap,pairing_outer,mulVec_transpose,dotProduct_comm,← dotProduct_mulVec]
    exact B.property x
  have m := Submodule.finrank_mono t
  rw [Submodule.finrank_map_subtype_eq,line_dim hh] at m
  exact (Nat.add_le_add v m).trans_eq L.finrank_range_add_finrank_ker

theorem Cut.six (k : Cut F K s z) (hh : h ≠ 0) (hit : ∀ i ∈ s, F.output i ∈ rowLine h)
    (size : 6 ≤ s.card) : s.card = 6 ∧ z ∈ directions (turn F) s h := by
  have e := price_rank hh _ le_rfl hit
  rw [line_dim hh] at e
  obtain ⟨u,_,x⟩ := k.output_count hh
  have l := x (by omega)
  have eq : directions (turn F) s h = ray z := Submodule.eq_of_le_of_finrank_le (k.one hh)
    (by rw [finrank_span_singleton k.nz];omega)
  exact ⟨by omega,eq.ge (in_ray _)⟩

end Rank41.Column

#print axioms Rank41.Column.Cut.six

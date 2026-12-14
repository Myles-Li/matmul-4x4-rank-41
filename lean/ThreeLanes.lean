import TripleScreen

/-! # Three rows at every column violate the rank sum -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


variable {r s : Radial 40}

theorem rows_identical {b z x y : V} (nz : z ≠ 0)
    (m : b ⬝ᵥ z = 0) (i : b ⬝ᵥ x ≠ 0) (j : b ⬝ᵥ y ≠ 0)
    (size : finrank ℂ s.pairSpace ≤ 6)
    (l : 3 ≤ finrank ℂ (s.rowPairAt z)) (k : 3 ≤ finrank ℂ (s.rowPairAt x))
    (q : 3 ≤ finrank ℂ (s.rowPairAt y)) : s.rowPairAt x = s.rowPairAt y := by
  have t : LinearMap.range (s.lanes z) ≤ LinearMap.ker (s.visit b) := by
    rintro _ ⟨u,rfl⟩
    rw [LinearMap.mem_ker,visit_lane,m,zero_smul]
  have g := Submodule.finrank_mono t
  rw [LinearMap.finrank_range_of_inj (s.lane_inj nz)] at g
  have e := (s.visit b).finrank_range_add_finrank_ker
  have d : finrank ℂ (LinearMap.range (s.visit b)) ≤ 3 :=
    (show ∀ a b c n : ℕ, a+b=n → n≤6 → 3≤c → c≤b → a≤3 by intros;omega) _ _ _ _ e size l g
  exact (Submodule.eq_of_le_of_finrank_le (s.rowPair_le i) (d.trans k)).trans
    (Submodule.eq_of_le_of_finrank_le (s.rowPair_le j) (d.trans q)).symm

theorem Mirror.no_three_axes (m : r.Mirror s) (o : r.Selected)
    (g : Screened r.F r.y) (size : finrank ℂ s.pairSpace ≤ 6)
    (l : ∀ t, 3 ≤ finrank ℂ (s.rowPairAt (r.axis t))) : False := by
  have i := rows_identical (s := s) (b := r.e) (r.axis_ne 0) (r.axis_e 0)
    ((r.axis_e 1).trans_ne one_ne_zero) ((r.axis_e 2).trans_ne (by norm_num)) size (l _) (l _) (l _)
  have j := rows_identical (s := s) (b := r.d - r.e) (x := r.axis 0) (y := r.axis 2)
    (r.axis_ne 1) (by rw [sub_dotProduct,axis_d,axis_e,sub_self])
    (by rw [sub_dotProduct,axis_d,axis_e,sub_zero];exact one_ne_zero)
    (by rw [sub_dotProduct,axis_d,axis_e];norm_num) size (l _) (l _) (l _)
  apply m.no_triple o g (l 2)
  intro z hz p hp
  apply s.laneColumns_iff.mp
  exact (r.axes_generated one_ne_zero (s.laneColumns_iff.mpr (j.ge hp))
    (s.laneColumns_iff.mpr (i.ge hp))) hz

theorem Mirror.coarse (m : r.Mirror s) (o : r.Selected)
    (g : Screened r.F r.y) (size : finrank ℂ s.pairSpace ≤ 6) :
    3 * finrank ℂ r.G ≤ 4 * finrank ℂ r.Q + 4 := by
  by_contra! bad
  apply m.no_three_axes o g size
  intro t
  obtain ⟨u,v,h⟩ := m.front.row
  obtain ⟨w,p⟩ := h.onto (-t,1)
  have c := r.transmitting_count m (t := t) (w := w) (congrArg Prod.fst p) (congrArg Prod.snd p)
  have l := r.twin_size (q := s.p) m.front m.scores
  have d := r.shadow_size (q := s.p) m.scores w
  have k := (r.watchMove s.p).finrank_range_add_finrank_ker
  have a := Submodule.finrank_map_le (LinearMap.fst ℂ V V) (r.transmitting s (r.axis t) w)
  exact le_trans (show 3 ≤ finrank ℂ (r.transmitting s (r.axis t) w) by omega)
    (Submodule.finrank_mono r.trans_le)

end Rank41.Radial

#print axioms Rank41.Radial.Mirror.no_three_axes
#print axioms Rank41.Radial.Mirror.coarse

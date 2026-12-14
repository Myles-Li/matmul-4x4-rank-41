import ColumnExclusion
import Lower40

/-! # Exactly two inactive labels on the chosen chart -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


theorem Mirror.silent_eq {r s : Radial n} (m : r.Mirror s) : s.I = r.I := by
  ext i
  simp only [I,mem_zeros,X,m.left,m.sx,m.sy,tr_outer]

set_option maxHeartbeats 1600000 in
theorem short_counts (r : Radial 40) (o : r.RegularData) (h3 : 3 ≤ r.I.card) :
    finrank ℂ r.simult ≤ 16 ∧ finrank ℂ r.Q ≤ 4 ∧ finrank ℂ r.Q < finrank ℂ r.G ∧
    (3 * finrank ℂ r.G ≤ 4 * finrank ℂ r.Q + 4 → finrank ℂ r.simult ≤ 15) := by
  have g := o.strong
  have a := r.dim_pair_le
  have b := r.dimJ
  have c := r.dim_G
  have d := r.quotient_dim
  have e := r.double_bound g
  have f := r.dimW
  have k := r.vertical_estimate g.cov
  have h : finrank ℂ r.H ≤ 4 := r.H.finrank_le.trans dimV.le
  have l := r.tight_vertical g.cov
  have t := r.tight_at_four g
  have i := r.moving_cut g.cov
  have u := r.four_cut g (by decide)
  have v (e : finrank ℂ r.E ≤ finrank ℂ r.H) := r.graph_cap (r.graph_if_equal e)
  have nb (e : finrank ℂ r.E ≤ finrank ℂ r.H) := r.no_block o.read (r.graph_if_equal e)
  have sl := r.pair_bound15 o.reg g.cov (by decide)
  have sd := r.dim_simult
  have st := r.sixteen_limit g.cov
  have gr := r.graph_six g o.smooth
  omega


theorem active38 {r s : Radial 40} (m : r.Twin s) (u : r.RegularData)
    (v : s.RegularData) : r.I.card = 2 ∧ s.I.card = 2 := by
  have e := m.toMirror.silent_eq
  suffices p : r.I.card = 2 from ⟨p,e.symm ▸ p⟩
  by_contra bad
  have h : 3 ≤ r.I.card := by have a := r.size; omega
  obtain ⟨b,c,g,_⟩ := s.short_counts v (by rw [e]; exact h)
  have small := (r.short_counts u h).2.2.2 (r.reverse_sixteen m b)
  exact Nat.not_le.mpr g (s.reverse_small m.toMirror.reverse u.reg (by decide) small c)

end Rank41.Radial

#print axioms Rank41.Radial.active38

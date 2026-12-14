import TwinColumn
import Lower38
import MovingLimit
import FourSliceBound

/-! # Excluding length 38 by using both directions of a chart -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence


namespace Radial
variable {n : ℕ} (r : Radial n)

theorem tight_at_four (g : r.Strong) (h : 4 ≤ finrank ℂ r.H)
    (j : finrank ℂ r.J ≤ finrank ℂ r.E + 2 * finrank ℂ r.W) :
    finrank ℂ r.pairSpace ≤ 3 * finrank ℂ r.W :=
  r.tight_limit g ⟨g.cov,r.full_H h,j⟩

theorem moving_cut (g : r.Covered) (j : n ≤ 29 + r.I.card + finrank ℂ r.J) :
    finrank ℂ r.pairSpace ≤ finrank ℂ r.E + 1 :=
  r.moving_limit g (by have t := r.dim_simult; omega)

theorem four_cut (g : r.Strong) (size : n ≤ 40) (d : finrank ℂ r.H = 3)
    (e : finrank ℂ r.E = 3) (j : finrank ℂ r.J ≤ 4) : finrank ℂ r.pairSpace ≤ 6 :=
  r.four_slices g (by have two := r.size; omega) (r.graph_if_equal (by omega)) d e j

theorem counts38 (r : Radial 38) (g : r.Strong) :
    4 * finrank ℂ r.Q < 3 * finrank ℂ r.G ∧ 5 ≤ finrank ℂ r.J := by
  have s := r.size
  have a := r.dim_pair_le
  have b := r.dimJ
  have c := r.dim_G
  have d := r.quotient_dim
  have e := r.double_bound g
  have f := r.dimW
  have k := r.vertical_estimate g.cov
  have h : finrank ℂ r.H ≤ 4 := r.H.finrank_le.trans dimV.le
  have p := r.all_cut
  have q := r.plane_cut
  have l := r.tight_vertical g.cov
  have t := r.tight_at_four g
  have i := r.moving_cut g.cov
  have u := r.four_cut g (by decide)
  have v (e : finrank ℂ r.E ≤ finrank ℂ r.H) := r.graph_cap (r.graph_if_equal e)
  omega

theorem exclude38 {r s : Radial 38} (m : r.Twin s) : False := by
  have a := (r.counts38 m.front).1
  have b := (s.counts38 m.back).2
  have p := r.reverse_bound m a
  omega

end Radial

theorem lower39 : LowerBound ℂ 39 := by
  apply (lower_iff 38).mpr
  intro F h _
  obtain ⟨r,s,m⟩ := Radial.twins F h (by decide)
  exact Radial.exclude38 m

theorem rational39 :
    ∀ r, OMA.S_aist_rank_4x4_matrix_multiplication_char0.HasRankDecomposition r → 39 ≤ r :=
  catalogue_of_complex lower39

end Rank41

#print axioms Rank41.Radial.exclude38
#print axioms Rank41.lower39
#print axioms Rank41.rational39

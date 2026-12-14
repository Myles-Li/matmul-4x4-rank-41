import TightLimit
import Lower37

/-! # Excluding length 37 -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence


namespace Radial
variable {n : ℕ} (r : Radial n)

theorem graph_if_equal (h : finrank ℂ r.E ≤ finrank ℂ r.H) : r.Graph := by
  have a := r.dimW
  have w := Submodule.finrank_eq_zero.mp (show finrank ℂ r.W = 0 by omega)
  intro t ht
  have m : t ∈ r.W := ht
  rwa [w,Submodule.mem_bot] at m

theorem full_H (h : 4 ≤ finrank ℂ r.H) : r.H = ⊤ :=
  Submodule.eq_top_of_finrank_eq (le_antisymm r.H.finrank_le (dimV.le.trans h))

theorem exclude37 (r : Radial 37) (g : r.Strong) : False := by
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
  by_cases m : 4 ≤ finrank ℂ r.H ∧
      finrank ℂ r.J ≤ finrank ℂ r.E + 2 * finrank ℂ r.W
  · have t := r.tight_limit g ⟨g.cov,r.full_H m.1,m.2⟩
    omega
  have two : r.I.card = 2 := by omega
  have gr := r.graph_if_equal (by omega)
  have t := r.full_exclusion two gr (by omega) (by omega)
  omega

end Radial

theorem lower38 : LowerBound ℂ 38 := by
  apply (lower_iff 37).mpr
  intro F h _
  obtain ⟨r,_,g⟩ := Radial.choose_strong_radial F h (by decide)
  exact r.exclude37 g

theorem rational38 :
    ∀ r, OMA.S_aist_rank_4x4_matrix_multiplication_char0.HasRankDecomposition r → 38 ≤ r :=
  catalogue_of_complex lower38

end Rank41

#print axioms Rank41.Radial.exclude37
#print axioms Rank41.lower38
#print axioms Rank41.rational38

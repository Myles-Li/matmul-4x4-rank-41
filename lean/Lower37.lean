import Lower36
import RadialSize
import ColumnBound

/-! # Excluding length 36 -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

namespace Radial
variable {n : ℕ} (r : Radial n)

theorem all_cut (big : n + 7 ≤ 40 + finrank ℂ r.J) :
    finrank ℂ r.pairSpace ≤ 2 * finrank ℂ r.E := by
  by_contra! lt
  have b := r.column_limit (r.column_all lt) big
  omega

theorem plane_cut (pos : 0 < finrank ℂ r.E) (big : n + 9 ≤ 40 + finrank ℂ r.J) :
    finrank ℂ r.pairSpace < 2 * finrank ℂ r.E := by
  by_contra! ge
  have b := r.column_limit (r.column_plane pos ge) (by omega)
  omega

theorem exclude36 (r : Radial 36) : False := by
  have a := r.dim_pair_le
  have b := r.dimJ
  have c := r.dim_E_D
  have d := r.quotient_dim
  have e := r.commutator_bound
  have f := r.dim_vertical
  have g := r.dim_E_J
  have h := r.size
  have i : finrank ℂ r.H ≤ 4 := (Submodule.finrank_le r.H).trans (by simp [V,V4])
  have hi : 3 ≤ finrank ℂ r.J := by omega
  have pos : 0 < finrank ℂ r.E := by omega
  have s := r.all_cut (by omega)
  have t := r.plane_cut pos
  by_cases two : r.I.card = 2
  · have u := r.vert_rank (r.covers two)
    have v := r.tight_vertical (r.covers two)
    omega
  · omega

end Radial

theorem lower37 : LowerBound ℂ 37 := by
  apply (lower_iff 36).mpr
  intro F h _
  obtain ⟨r,_⟩ := Radial.choose F h le_rfl
  exact r.exclude36

theorem rational37 :
    ∀ r, OMA.S_aist_rank_4x4_matrix_multiplication_char0.HasRankDecomposition r → 37 ≤ r :=
  catalogue_of_complex lower37

end Rank41

#print axioms Rank41.Radial.exclude36
#print axioms Rank41.lower37
#print axioms Rank41.rational37

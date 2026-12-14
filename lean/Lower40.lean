import Counts39

/-! # Excluding length 39 by complementary support counts and a reverse pencil -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence


theorem Radial.exclude39 {r s : Radial 39} (m : r.Twin s)
    (u : r.RegularData) (v : s.RegularData) : False := by
  obtain ⟨b,c,g,_⟩ := s.counts39 v
  have small := (r.counts39 u).2.2.2 (r.reverse_sixteen m b)
  have bad := s.mirror_pair m.toMirror.reverse g c
  rcases r.regular_pair u.reg m.front.cov (by decide) bad with e | ⟨e,_⟩ <;> omega

theorem lower40 : LowerBound ℂ 40 := by
  apply (lower_iff 39).mpr
  intro F h _
  obtain ⟨r,s,m,u,v,_⟩ := Radial.good_twins F h (by decide)
  exact Radial.exclude39 m u v

theorem rational40 :
    ∀ r, OMA.S_aist_rank_4x4_matrix_multiplication_char0.HasRankDecomposition r → 40 ≤ r :=
  catalogue_of_complex lower40

end Rank41

#print axioms Rank41.Radial.exclude39
#print axioms Rank41.lower40
#print axioms Rank41.rational40

import Lower38
import SixSurface

/-! # A length estimate independent of the number of inactive coordinates -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter


theorem no_wide_column {n : ℕ} (r : Radial n) (cov : r.Covered)
    (sm : finrank ℂ r.simult ≤ 13) : ¬ r.HasColumn 4 := by
  rintro ⟨z,u,v,hz,_,al,b⟩
  have a := r.graph_size cov al
  let U := LinearMap.range (r.firstOf z u)
  have dim : finrank ℂ U = finrank ℂ (r.Γ z u) := LinearMap.finrank_range_of_inj (r.first_inj z u)
  obtain ⟨L,hL⟩ := (send r.F r.X).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr r.xinj)
  let H := L.comp (pack r.F (vecMulVec z.val u))
  have act (x : r.Γ z u) : H (r.firstOf z u x) = r.secondOf z u x := by
    change L (send r.F (r.firstOf z u x) (vecMulVec z.val u)) = _
    rw [r.word_eq]
    exact LinearMap.congr_fun hL _
  suffices out : finrank ℂ U ≤ 5 + finrank ℂ (unseen r.F (vecMulVec z.val u)) ∧
      (8 ≤ finrank ℂ U → finrank ℂ U ≤ 4 + finrank ℂ (unseen r.F (vecMulVec z.val u))) by
    omega
  apply r.crossed_limit U.subtype (H.domRestrict U) U.subtype_injective _ hz
  · rintro ⟨_,x,rfl⟩
    exact kill_z x.val.1
  · rintro ⟨_,x,rfl⟩
    change vecMul r.y (H (r.firstOf z u x)) = 0
    rw [act]
    exact x.val.2.property
  · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    change r.firstOf z u x * H (r.firstOf z u y) =
      r.firstOf z u y * H (r.firstOf z u x)
    rw [act,act,r.crosses]
  · rintro ⟨_,x,rfl⟩ hx
    exact r.graph_unseen z u x ((act x).symm.trans hx)
  · omega
  · rintro ⟨_,x,rfl⟩
    exact loses x.val.1


theorem at_least_35 {n : ℕ} (r : Radial n) (g : r.Strong) :
    35 + r.I.card ≤ n := by
  have a := r.dim_pair_le
  have b := r.dimJ
  have d := r.quotient_dim
  have e := r.double_bound g
  have f := r.dimW
  have k := r.vertical_estimate g.cov
  have h : finrank ℂ r.H ≤ 4 := r.H.finrank_le.trans dimV.le
  have l := r.tight_vertical g.cov
  have x := r.dim_G
  have t := r.dim_simult
  have v (m : finrank ℂ r.E ≤ finrank ℂ r.H) := r.graph_cap (r.graph_if_equal m)
  by_contra! bad
  have m : 0 < finrank ℂ r.E := by omega
  have sm : finrank ℂ r.simult ≤ 13 := by omega
  exact no_wide_column r g.cov sm (r.column_plane m (by omega))

end Rank41.Minor

#print axioms Rank41.Minor.at_least_35

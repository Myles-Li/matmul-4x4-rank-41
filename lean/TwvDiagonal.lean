import TwvFlatLine

/-! # A nonvanishing diagonal correction on a null row -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

theorem res_switch (u : r.pairSpace) (c d : V) :
    t.res (t.A c (t.A d u)) = t.res (t.A d (t.A c u)) := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro a
  have h := t.residual_comm x a c d u
  rw [t.comm_apply,map_sub,sub_eq_zero] at h
  exact h

theorem nonzero_diag (s : ¬ r.HasPair) (k : finrank ℂ (LinearMap.ker t.res) = 2)
    (nst : ¬ t.Stable) {u : r.pairSpace} (nu : u ≠ 0) (hu : u ∈ t.nullRows) :
    ∃ c, t.res (t.A c (t.A c u)) ≠ 0 := by
  unfold Stable at nst
  push Not at nst
  obtain ⟨v,z,c,n⟩ := nst
  have hv : v ∈ LinearMap.ker t.res := z
  have hh := (t.null_iff u).mp hu
  have e : v ∈ LinearMap.range (t.A.flip u) := by rwa [t.fill_flat s k nu hu]
  obtain ⟨d,hd⟩ := e
  change t.A d u = v at hd
  obtain ⟨a,b,h⟩ := split_two k (t.null_le hu) nu hv (t.res.comp (t.A c))
    (hh c) n (t.A c u) (hh c)
  have nb : b ≠ 0 := by
    intro e
    apply n
    rw [← hd,t.res_switch,h,e,zero_smul,add_zero,map_smul,map_smul,hh,smul_zero]
  refine ⟨c,?_⟩
  rw [h,map_add,map_smul,map_smul,map_add,map_smul,map_smul,hh,smul_zero,zero_add]
  exact smul_ne_zero nb n

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.res_switch
#print axioms Rank41.Twv.Frame.nonzero_diag

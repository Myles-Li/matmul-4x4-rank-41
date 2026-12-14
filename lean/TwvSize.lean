import TwvBlankRanks

/-! # The dimensions remaining after closure -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

theorem null_strict (nz : t.live ≠ ⊥) :
    finrank ℂ t.nullRows < finrank ℂ (LinearMap.ker t.res) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne t.null_le ?_
  intro e
  apply nz
  apply t.stable_iff.mp
  intro u z c
  exact (t.null_iff u).mp (by rw [e,LinearMap.mem_ker]; exact z) c

theorem stable_null (two : r.I.card = 2) (z : t.live = ⊥) :
    t.nullRows = LinearMap.ker t.res ∧ t.blank = t.pool := by
  have eq : t.nullRows = LinearMap.ker t.res := by
    apply le_antisymm t.null_le
    intro u h
    exact (t.null_iff u).mpr ((t.stable_iff.mpr z) u h)
  refine ⟨eq,le_antisymm inf_le_left ?_⟩
  intro T h
  rw [t.blank_iff]
  refine ⟨h,?_⟩
  intro c
  obtain ⟨l,y,b⟩ := (t.slice_iff _).mp (((t.pool_iff T).mp h).2 c)
  rw [z,Submodule.mem_bot] at y b
  obtain ⟨u,e⟩ := t.exact_base two l y
  rw [← e,pulse_base,t.normalized] at b
  exact ⟨u,by rw [eq]; exact b,e⟩

theorem null_lower (two : r.I.card = 2) (wide : Wide r.F r.y) (cl : t.Closed)
    (g : finrank ℂ t.live = 1) (k : finrank ℂ (LinearMap.ker t.res) = 3) :
    finrank ℂ t.nullRows = 1 ∨ finrank ℂ t.nullRows = 2 := by
  obtain ⟨f,p⟩ := test_exists g
  have a := t.dim_piece
  have b := t.dim_slice two wide
  have d := t.dim_signal two cl p
  have u := (t.sliceSpace.map (signal n f)).finrank_le
  rw [dimV] at u
  have m := t.null_strict (fun e => by rw [e,finrank_bot] at g; contradiction)
  omega

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.null_strict
#print axioms Rank41.Twv.Frame.stable_null
#print axioms Rank41.Twv.Frame.null_lower

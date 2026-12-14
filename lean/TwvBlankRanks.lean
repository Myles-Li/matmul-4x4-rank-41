import TwvBlank
import TwvTriangle

/-! # Counting the uncorrected tensor kernel -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

theorem blank_zero (no : NoColumn r) (small : finrank ℂ t.nullRows ≤ 1) :
    t.blank = ⊥ := by
  apply bot_unique
  intro T h
  rw [Submodule.mem_bot]
  obtain ⟨m,l⟩ := (t.blank_iff _).mp h
  by_cases z : t.nullRows = ⊥
  · apply LinearMap.ext
    intro c
    have e := l c
    rwa [z,Submodule.map_bot,Submodule.mem_bot] at e
  have k := positive_sub z
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  have e (c : V) : ∃ a : ℂ, T c = a • t.base u := by
    obtain ⟨v,hv,d⟩ := l c
    obtain ⟨a,rfl⟩ := line_scale (show finrank ℂ t.nullRows = 1 by omega) hu nu hv
    exact ⟨a,by rw [← d,map_smul]⟩
  obtain ⟨x,rfl⟩ := rowTerm_exists e
  by_cases nx : x = 0
  · apply LinearMap.ext
    intro c
    rw [rowTerm_eq,nx,dotProduct_zero,zero_smul]
    rfl
  exact (t.single_obstruction no nx nu ((t.null_iff _).mp hu)
    ((t.pool_iff _).mp m).1).elim

theorem bound_shape (f : TestForm) (k : ℕ)
    (l : finrank ℂ (t.sliceSpace.map (signal n f)) ≤ k) :
    finrank ℂ (t.pool.map (shape n f)) ≤ triangle k := by
  apply symmetric_dim _ _ _ _ k l
  · rintro _ ⟨T,h,rfl⟩
    exact symmetric f ((t.pool_iff _).mp h).1
  rintro _ ⟨T,h,rfl⟩ c
  exact ⟨_,((t.pool_iff _).mp h).2 c,rfl⟩

theorem blank_three (two : r.I.card = 2) (wide : Wide r.F r.y) (cl : t.Closed)
    (g : finrank ℂ t.live = 1) (k : finrank ℂ (LinearMap.ker t.res) = 3)
    (q : finrank ℂ t.nullRows = 2) : 3 ≤ finrank ℂ t.blank := by
  obtain ⟨f,p⟩ := test_exists g
  have a := t.dim_piece
  have b := t.dim_slice two wide
  have c := t.dim_pool two wide cl
  have d := t.dim_signal two cl p
  have e := t.dim_shape two cl p
  have u : finrank ℂ (t.pool.map (shape n f)) ≤ 6 := t.bound_shape f 3 (by omega)
  omega

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.blank_zero
#print axioms Rank41.Twv.Frame.bound_shape
#print axioms Rank41.Twv.Frame.blank_three

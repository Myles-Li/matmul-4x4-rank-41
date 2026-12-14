import TwvBlankRanks

/-! # The scalar symmetric cases of dimensions seven and nine -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

def Displays (f : TestForm) (d : ℕ) : Prop :=
  Separates t.live f ∧
  t.sliceSpace.map (signal n f) = ⊤ ∧
  finrank ℂ (t.pool.map (shape n f)) = d ∧
  (∀ C ∈ t.pool.map (shape n f), Sym C) ∧
  (∀ T ∈ t.pool, shape n f T = 0 → T = 0)

theorem display (two : r.I.card = 2) (wide : Wide r.F r.y) (cl : t.Closed)
    (no : NoColumn r) (g : finrank ℂ t.live = 1) {m : ℕ}
    (z : finrank ℂ t.nullRows = m) (low : m ≤ 1)
    (k : finrank ℂ (LinearMap.ker t.res) = 2 + m) :
    ∃ f, t.Displays f (7 + 2*m) := by
  obtain ⟨f,p⟩ := test_exists g
  have a := t.dim_piece
  have b := t.dim_slice two wide
  have c := t.dim_pool two wide cl
  have d := t.dim_signal two cl p
  have e := t.dim_shape two cl p
  have h := t.blank_zero no (z.trans_le low)
  rw [h,finrank_bot] at e
  refine ⟨f,p,?_,by omega,?_,?_⟩
  · exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dimV]; omega)
  · rintro _ ⟨T,s,rfl⟩
    exact symmetric f ((t.pool_iff _).mp s).1
  intro T u eq
  have y : T ∈ t.pool ⊓ LinearMap.ker (shape n f) := ⟨u,eq⟩
  rwa [t.shape_ker two cl p,h,Submodule.mem_bot] at y

theorem display_point {f : TestForm} {d : ℕ} (a : t.Displays f d)
    (two : r.I.card = 2) (wide : Wide r.F r.y) (cl : t.Closed) :
    atPoint (t.pool.map (shape n f)) r.y = ⊤ := by
  apply top_unique
  intro v _
  have h : v ∈ t.sliceSpace.map (signal n f) := by rw [a.2.1]; trivial
  obtain ⟨s,hs,rfl⟩ := h
  rw [← t.pool_onto two wide cl] at hs
  obtain ⟨T,hT,rfl⟩ := hs
  exact ⟨_,⟨T,hT,rfl⟩,rfl⟩

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.display
#print axioms Rank41.Twv.Frame.display_point

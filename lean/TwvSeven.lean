import TwvDisplayed

/-! # Local rank two in every nonzero member of the symmetric three-space -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

theorem signal_faithful (two : r.I.card = 2) (cl : t.Closed) {f : TestForm}
    (p : Separates t.live f) (z : t.nullRows = ⊥)
    {s : Datum n} (h : s ∈ t.sliceSpace) (e : signal n f s = 0) : s = 0 := by
  have a : s ∈ t.sliceSpace ⊓ LinearMap.ker (signal n f) := ⟨h,e⟩
  rwa [t.signal_ker two cl p,z,Submodule.map_bot,Submodule.mem_bot] at a

theorem shape_rank (two : r.I.card = 2) (cl : t.Closed) (no : ¬ r.HasPair)
    {f : TestForm} (p : Separates t.live f) (z : t.nullRows = ⊥)
    {T : Tensor n} (h : T ∈ t.pool) (ne : shape n f T ≠ 0)
    (y : shape n f T r.y = 0) : 2 ≤ rk (shape n f T) := by
  have m := ((t.pool_iff _).mp h).2
  have a : T r.y = 0 := t.signal_faithful two cl p z (m _) y
  obtain ⟨u,_,e⟩ := (t.edge_iff two cl T).mp ⟨h,a⟩
  have q : u ≠ 0 := by
    intro b
    apply ne
    apply LinearMap.ext
    intro c
    rw [← e,shape_eq,t.field_eq,b,map_zero,map_zero,map_zero]
    rfl
  apply (grid_rank no q).trans
  apply rk_mono
  intro c k
  have a := t.signal_faithful two cl p z (m c) k
  rw [← e,t.field_eq] at a
  have l := t.base_inj (a.trans (map_zero _).symm)
  change r.slice c u = 0
  rw [← t.read,l,map_zero]

def Seven (f : TestForm) : Prop :=
  t.Displays f 7 ∧
  atPoint (t.pool.map (shape n f)) r.y = ⊤ ∧
  (∀ C ∈ t.pool.map (shape n f), C ≠ 0 → C r.y = 0 → 2 ≤ rk C) ∧
  (∀ s ∈ t.sliceSpace, signal n f s = 0 → s = 0)

theorem seven (two : r.I.card = 2) (wide : Wide r.F r.y) (cl : t.Closed)
    (s : ¬ r.HasPair) (no : NoColumn r) (g : finrank ℂ t.live = 1)
    (k : finrank ℂ (LinearMap.ker t.res) = 2) (z : t.nullRows = ⊥) :
    ∃ f, t.Seven f := by
  obtain ⟨f,d⟩ := t.display two wide cl no g (m := 0)
    (by rw [z,finrank_bot]) (by decide) k
  refine ⟨f,d,t.display_point d two wide cl,?_,fun _ => t.signal_faithful two cl d.1 z⟩
  rintro _ ⟨T,h,rfl⟩
  exact t.shape_rank two cl s d.1 z h

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.signal_faithful
#print axioms Rank41.Twv.Frame.shape_rank
#print axioms Rank41.Twv.Frame.seven

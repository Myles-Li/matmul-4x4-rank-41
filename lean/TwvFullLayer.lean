import TwvSlices

/-! # Closure of a layer reaching the full local space -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

theorem realize_live (two : r.I.card = 2) (wide : Wide r.F r.y)
    {w : Bil} (h : w ∈ t.live) :
    ∃ s ∈ t.sliceSpace, pulse n r.y s = w ∧ pulse n t.b s = 0 := by
  let U := t.sliceSpace ⊓ LinearMap.ker (pulse n t.b)
  have inc : t.live ≤ U.map (pulse n r.y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,c,z,rfl⟩
    obtain ⟨T,l,_,_,f⟩ := t.gen_lift two wide z
    obtain ⟨a,b⟩ := f c
    exact ⟨T c,⟨(t.slice_iff _).mpr
      ⟨l.1 c,by rw [a]; exact t.gen z c,by rw [b]; exact t.live.zero_mem⟩,b⟩,a⟩
  obtain ⟨s,⟨p,z⟩,q⟩ := inc h
  exact ⟨s,p,q,z⟩

theorem slice_by_y (two : r.I.card = 2) (wide : Wide r.F r.y)
    (all : t.piece = ⊤) {s : Datum n} (l : Legal r.F r.i r.j s)
    (h : pulse n r.y s ∈ t.live) : s ∈ t.sliceSpace := by
  obtain ⟨w,p,a,_⟩ := t.realize_live two wide h
  obtain ⟨u,e⟩ := t.base_difference two l (t.slice_iff w |>.mp p).1 a.symm
  rw [e]
  exact t.sliceSpace.add_mem ((t.base_mem u).mpr (by rw [all]; trivial)) p

theorem closed_full (two : r.I.card = 2) (wide : Wide r.F r.y)
    (all : t.piece = ⊤) : t.Closed := by
  have base (u : r.pairSpace) (c : V) : pulse n c (t.base u) ∈ t.live := by
    rw [pulse_base,← t.piece_iff,all]
    trivial
  intro s hs c
  obtain ⟨l,y,_⟩ := (t.slice_iff s).mp hs
  obtain ⟨u,h⟩ := t.live_le y
  obtain ⟨U,p,e,_⟩ := t.field_lifts two wide u
  obtain ⟨v,a⟩ := t.base_difference two l (p.1 t.b) (by
    rw [p.switch,e,pulse_base,t.normalized,h])
  rw [a,map_add,p.switch]
  exact t.live.add_mem (base v c) ((t.slice_iff _).mp
    (t.slice_by_y two wide all (p.1 c) (by rw [p.switch,e]; exact base _ _))).2.2

theorem closed_zero (two : r.I.card = 2) (z : t.live = ⊥) : t.Closed := by
  intro s hs c
  obtain ⟨l,y,b⟩ := (t.slice_iff s).mp hs
  rw [z,Submodule.mem_bot] at y b
  obtain ⟨u,rfl⟩ := t.exact_base two l y
  rw [pulse_base,t.normalized] at b
  rw [pulse_base]
  exact t.gen b c

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.realize_live
#print axioms Rank41.Twv.Frame.closed_full
#print axioms Rank41.Twv.Frame.closed_zero

import TwvLayer

/-! # Two slices and the induced coefficient space -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

def sliceSpace : Submodule ℂ (Datum n) := legalSpace r.F r.i r.j ⊓
  (t.live.comap (pulse n r.y) ⊓ t.live.comap (pulse n t.b))

theorem slice_iff (s : Datum n) :
    s ∈ t.sliceSpace ↔ Legal r.F r.i r.j s ∧ pulse n r.y s ∈ t.live ∧
      pulse n t.b s ∈ t.live := Iff.rfl

def Closed : Prop := ∀ s ∈ t.sliceSpace, ∀ c, pulse n c s ∈ t.live

theorem base_mem (u : r.pairSpace) : t.base u ∈ t.sliceSpace ↔ u ∈ t.piece := by
  rw [t.slice_iff,pulse_base,pulse_base,t.read_y,map_zero,t.normalized]
  exact ⟨fun h => h.2.2, fun h => ⟨t.base_legal _,t.live.zero_mem,h⟩⟩

theorem base_full (cl : t.Closed) {u : r.pairSpace} (h : u ∈ t.piece) (c : V) :
    t.A c u ∈ t.piece := by
  have m := cl _ ((t.base_mem u).mpr h) c
  rwa [pulse_base] at m

theorem base_difference (two : r.I.card = 2) {s w : Datum n}
    (hs : Legal r.F r.i r.j s) (hw : Legal r.F r.i r.j w)
    (e : pulse n r.y s = pulse n r.y w) : ∃ u, s = t.base u + w := by
  obtain ⟨u,h⟩ := t.exact_base two (hs.add (hw.smul (-1))) (by
    rw [map_add,map_smul,e,cancel_scalar])
  exact ⟨u,by rw [h,sum_scalar]⟩

theorem adjust_tensor (two : r.I.card = 2) {T : Tensor n} (h : Compatible r.F r.i r.j T)
    {w : Datum n} (hw : Legal r.F r.i r.j w)
    (e : pulse n r.y (T t.b) = pulse n r.y w) :
    ∃ U, Compatible r.F r.i r.j U ∧ U r.y = T r.y ∧ U t.b = w := by
  obtain ⟨u,a⟩ := t.base_difference two (h.1 _) hw e
  let L := system r.F r.i r.j
  refine ⟨T + (-1 : ℂ) • t.field u,L.add_mem h (L.smul_mem _ (t.field_ok two u)),?_,?_⟩
  · rw [LinearMap.add_apply,LinearMap.smul_apply,t.field_y,smul_zero,add_zero]
  rw [LinearMap.add_apply,LinearMap.smul_apply,t.field_b,a,add_comm _ w,
    add_assoc,cancel_scalar,add_zero]

theorem gen_lift (two : r.I.card = 2) (wide : Wide r.F r.y)
    {u : r.pairSpace} (z : t.res u = 0) :
    ∃ T, Compatible r.F r.i r.j T ∧ T r.y = t.base u ∧ T t.b = 0 ∧
      ∀ c, pulse n r.y (T c) = t.res (t.A c u) ∧ pulse n t.b (T c) = 0 := by
  obtain ⟨U,hU,eU,_⟩ := t.field_lifts two wide u
  obtain ⟨T,l,y,b⟩ := t.adjust_tensor two hU legal_zero (by
    rw [hU.switch,eU,pulse_base,t.normalized,z,map_zero])
  rw [eU] at y
  exact ⟨T,l,y,b,fun c => ⟨by rw [l.switch,y,pulse_base],by rw [l.switch,b,map_zero]⟩⟩

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.base_full
#print axioms Rank41.Twv.Frame.adjust_tensor
#print axioms Rank41.Twv.Frame.gen_lift

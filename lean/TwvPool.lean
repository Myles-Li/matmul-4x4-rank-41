import TwvFullLayer

/-! # Recovering every coefficient as an evaluation of a compatible tensor -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

def pool : Submodule ℂ (Tensor n) :=
  system r.F r.i r.j ⊓ ⨅ c, t.sliceSpace.comap (LinearMap.applyₗ c)

theorem pool_iff (T : Tensor n) :
    T ∈ t.pool ↔ Compatible r.F r.i r.j T ∧ ∀ c, T c ∈ t.sliceSpace := by
  simp only [pool,Submodule.mem_inf,system_iff,Submodule.mem_iInf,
    Submodule.mem_comap]
  exact Iff.rfl

theorem pool_by_two (cl : t.Closed) {U : Tensor n}
    (l : Compatible r.F r.i r.j U) (y : U r.y ∈ t.sliceSpace)
    (b : U t.b ∈ t.sliceSpace) : U ∈ t.pool := by
  rw [t.pool_iff]
  refine ⟨l,?_⟩
  intro c
  rw [t.slice_iff,l.switch c r.y,l.switch c t.b]
  exact ⟨l.1 c,cl _ y c,cl _ b c⟩

theorem field_mem (two : r.I.card = 2) (cl : t.Closed) {u : r.pairSpace} :
    t.field u ∈ t.pool ↔ u ∈ t.piece := by
  constructor
  · intro h
    have b := ((t.pool_iff _).mp h).2 t.b
    rwa [t.field_b,t.base_mem] at b
  intro hu
  exact t.pool_by_two cl (t.field_ok two u) (by rw [t.field_y]; exact t.sliceSpace.zero_mem)
    (by rwa [t.field_b,t.base_mem])

theorem slice_live (two : r.I.card = 2) (wide : Wide r.F r.y) :
    t.sliceSpace.map (pulse n r.y) = t.live := by
  apply le_antisymm
  · rintro _ ⟨s,hs,rfl⟩
    exact ((t.slice_iff s).mp hs).2.1
  intro w h
  obtain ⟨s,hs,a,_⟩ := t.realize_live two wide h
  exact ⟨s,hs,a⟩

theorem slice_lift (two : r.I.card = 2) (wide : Wide r.F r.y)
    {s : Datum n} (hs : s ∈ t.sliceSpace) :
    ∃ T, Compatible r.F r.i r.j T ∧ T r.y = s := by
  obtain ⟨l,y,_⟩ := (t.slice_iff _).mp hs
  obtain ⟨u,h⟩ := t.live_le y
  obtain ⟨U,p,e,L,q,f⟩ := t.field_lifts two wide u
  obtain ⟨v,a⟩ := t.base_difference two l (p.1 t.b) (by
    rw [p.switch,e,pulse_base,t.normalized,h])
  obtain ⟨V,m,g,_⟩ := t.field_lifts two wide v
  exact ⟨V+L,(system r.F r.i r.j).add_mem m q,by rw [LinearMap.add_apply,g,f,a]⟩

theorem pool_onto (two : r.I.card = 2) (wide : Wide r.F r.y) (cl : t.Closed) :
    atPoint t.pool r.y = t.sliceSpace := by
  apply le_antisymm
  · rintro _ ⟨T,hT,rfl⟩
    exact ((t.pool_iff _).mp hT).2 _
  intro s hs
  obtain ⟨T,l,e⟩ := t.slice_lift two wide hs
  obtain ⟨z,hz,a,_⟩ := t.realize_live two wide (cl s hs t.b)
  obtain ⟨U,m,y,b⟩ := t.adjust_tensor two l ((t.slice_iff _).mp hz).1 (by
    rw [l.switch,e,a])
  rw [e] at y
  exact ⟨U,t.pool_by_two cl m (by rwa [y]) (by rwa [b]),y⟩

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.field_mem
#print axioms Rank41.Twv.Frame.slice_live
#print axioms Rank41.Twv.Frame.pool_onto

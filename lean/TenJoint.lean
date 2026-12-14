import TenLow

/-! # Two scalar projections separate the six coefficients -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {f j : TestForm}

def Joint (t : Twv.Frame r) (f j : TestForm) :=
  ∀ w ∈ t.live, f w = 0 → j w = 0 → w = 0

namespace System
variable (g : System t)
include g

theorem companion (h : Audible t f) : ∃ j, Joint t f j := by
  obtain ⟨u,a,b⟩ := h
  have p : t.live.map f ≠ ⊥ := by
    intro e
    have m : f u ∈ t.live.map f := ⟨_,a,rfl⟩
    rw [e,Submodule.mem_bot] at m
    exact b m
  have k := balance t.live f
  have s := (t.live.map f).finrank_le
  rw [finrank_self] at s
  have l := positive_sub p
  rw [g.live] at k
  obtain ⟨j,w⟩ := test_exists (G := t.live ⊓ LinearMap.ker f) (by omega)
  exact ⟨j,fun z hz nz => w z ⟨hz,nz⟩⟩

theorem joint_faith (p : Joint t f j) {s : Datum 40} (a : s ∈ t.sliceSpace)
    (b : signal 40 f s = 0) (c : signal 40 j s = 0) : s = 0 := by
  have v (x : V) : pulse 40 x s = 0 := p _ (g.closed s a x)
    (by rw [← signal_dot,b,dotProduct_zero]) (by rw [← signal_dot,c,dotProduct_zero])
  obtain ⟨u,rfl⟩ := t.exact_base g.two ((t.slice_iff _).mp a).1 (v r.y)
  have l : u ∈ t.nullRows := (t.null_iff u).mpr fun x => by rw [← pulse_base,v]
  rw [g.clear,Submodule.mem_bot] at l
  rw [l,map_zero]

theorem cut_faith (p : Joint t f j) {T : Tensor 40} (a : T ∈ cut t f)
    (z : shape 40 j T = 0) : T = 0 := by
  apply LinearMap.ext
  intro c
  have h := cut_at a c
  exact g.joint_faith p h.1 h.2 (LinearMap.congr_fun z c)

end System

end Rank41.Ten

#print axioms Rank41.Ten.System.companion
#print axioms Rank41.Ten.System.joint_faith
#print axioms Rank41.Ten.System.cut_faith

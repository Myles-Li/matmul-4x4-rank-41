import CohortPlaneHeavy

/-! # Changing the scalar coordinate on the projection line -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart

def tilt (a : ℂ) : Chart t where
  toSystem := d.toSystem
  eligible := d.eligible
  f := d.f
  j := d.j - a • d.f
  joint := by
    intro w h f u
    apply d.joint w h f
    rwa [LinearMap.sub_apply,LinearMap.smul_apply,f,smul_zero,sub_zero] at u

abbrev planeAt (a : ℂ) := (d.tilt a).direction

theorem tilted (a : ℂ) (s : Datum 40) :
    signal 40 (d.tilt a).j s = signal 40 d.j s - a • signal 40 d.f s := rfl

theorem planeAt_iff {a : ℂ} {u : V} :
    u ∈ d.planeAt a ↔ ∃ s ∈ t.sliceSpace, signal 40 d.f s = u ∧ signal 40 d.j s = a • u := by
  constructor
  · rintro ⟨s,⟨k,v⟩,rfl⟩
    refine ⟨s,k,rfl,?_⟩
    change signal 40 (d.tilt a).j s = 0 at v
    rw [d.tilted,sub_eq_zero] at v
    exact v
  rintro ⟨s,k,rfl,h⟩
  exact ⟨s,⟨k,LinearMap.mem_ker.mpr (by rw [d.tilted,h,sub_self])⟩,rfl⟩

def Marked (a : ℂ) (s : Finset (Fin 40)) :=
  ∃ Z, (d.tilt a).Regular Z ∧ Shares r Z s

variable {d} {a b : ℂ} {s : Finset (Fin 40)}

theorem Marked.full (m : d.Marked a s) (e : a ≠ b) :
    d.planeAt a ≤ (known t s).map (signal 40 (d.tilt b).j) := by
  obtain ⟨Z,p,w⟩ := m
  rintro _ ⟨u,k,rfl⟩
  apply ((Submodule.map (signal 40 (d.tilt b).j) (known t s)).smul_mem_iff (sub_ne_zero.mpr e)).mp
  refine ⟨u,p.knows w k,?_⟩
  have h := LinearMap.mem_ker.mp k.2
  rw [d.tilted,sub_eq_zero] at h
  rw [d.tilted,h,sub_smul]
  rfl

theorem Marked.heavy (m : d.Marked a s) : Heavy r.F s (d.planeAt a) := by
  obtain ⟨_,p,w⟩ := m
  exact p.heavy w

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.planeAt_iff
#print axioms Rank41.Ten.Chart.Marked.full

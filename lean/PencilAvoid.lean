import FinitePencil
import GeneralPoint

/-! # Simultaneous avoidance along a complex line -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


open Filter Topology

theorem escape_along (H : Submodule ℂ V) {v : V} (nv : v ∉ H) (w : V) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), step w v t ∉ H := by
  by_cases p : w ∈ H
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have nt : t ≠ 0 := ht
    intro q
    have b := (H.add_mem_iff_right p).mp q
    exact nv ((H.smul_mem_iff nt).mp b)
  · have r : step w v 0 ∉ H := by simpa using p
    exact eventually_nhdsWithin_of_eventually_nhds
      ((cont_step w v).continuousAt (H.closed_of_finiteDimensional.isOpen_compl.mem_nhds r))

theorem avoid_family {ι : Type} [Finite ι] (H : ι → Submodule ℂ V)
    (h : ∀ i, H i ≠ ⊤) {P : V → Prop} (w : V)
    (hw : ∀ v : V, ∀ᶠ t in 𝓝 (0 : ℂ), P (step w v t)) :
    ∃ y, P y ∧ ∀ i, y ∉ H i := by
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top H h
  have all : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i, step w v t ∉ H i :=
    eventually_all.mpr fun i => escape_along _ (hv i) _
  obtain ⟨t,good,avoid⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds (hw v)).and all).exists
  exact ⟨_,good,avoid⟩

end Rank41.Pencil

#print axioms Rank41.Pencil.avoid_family

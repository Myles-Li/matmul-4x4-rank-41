import NineMotion

/-! # Restricting the simultaneous system to a three-space -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


abbrev layer (t : Twv.Frame r) :=
  (t.pool ⊓ LinearMap.ker (LinearMap.applyₗ (axis0 r)) : Submodule ℂ (Tensor 40))

abbrev faces (t : Twv.Frame r) := atPoint (layer t) r.y

namespace Section
variable (d : Section r s t)
include d

theorem complete : t.piece = ⊤ := Submodule.eq_top_of_finrank_eq
  (by rw [← t.dim_piece,d.loss,d.live,d.four])

theorem has_field (u : r.pairSpace) : t.field u ∈ t.pool :=
  (t.field_mem d.chart.chosen.two d.closed).mpr (by rw [d.complete];trivial)

theorem into_pool {T : Tensor 40} (k : Compatible r.F r.i r.j T)
    (h : T r.y ∈ t.sliceSpace) : T ∈ t.pool := by
  apply (t.pool_iff _).mpr
  refine ⟨k,fun c => t.slice_by_y d.chart.chosen.two d.chart.slots.2.2 d.complete
    (k.1 c) ?_⟩
  rw [k.switch]
  exact d.closed _ h _

theorem core {u : r.pairSpace} (h : u ∈ r.onPlane s.p) :
    t.field u ∈ layer t := by
  refine ⟨d.has_field u,?_⟩
  change t.field u (axis0 r) = 0
  rw [t.field_eq]
  have a : u ∈ r.onPlane (axis0 r) := (plane_eq d.chart.toMirror d.silent).symm ▸ h
  rw [show t.A (axis0 r) u = 0 by
    apply t.ok.1
    rw [t.read,map_zero]; exact a,map_zero]

theorem lifts (k : RegularAt r.F r.y) {u : r.pairSpace} (h : u ∈ r.onPlane s.p) (c : V) :
    ∃ U ∈ layer t, U r.y = t.field u c ∧ U c ∈ faces t := by
  have a := d.core h
  have j := (t.pool_iff _).mp a.1
  have l : t.field u ∈ fixed r.F r.i r.j ∅ :=
    ⟨j.1,a.2,_,t.field_carried d.chart.chosen.two u,by simp⟩
  obtain ⟨U,⟨v,n,_⟩,m,T,⟨z,b,_⟩,e⟩ := (k ∅ r.i r.j).spread l (t.field_y _) c
  have w := d.into_pool v (by rw [m];exact j.2 _)
  exact ⟨U,⟨w,n⟩,m,T,⟨d.into_pool z (by rw [e];exact ((t.pool_iff _).mp w).2 _),b⟩,e⟩

end Section

end Rank41.Nine

#print axioms Rank41.Nine.Section.lifts

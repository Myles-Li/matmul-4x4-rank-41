import ExtraLocked

/-! # A pair of independent radial rows when the paired space of rows has dimension three -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


def ends : Fin 2 → Fin 6 := ![4,5]

theorem end_pair (s : Split r) (b : V) (B : r.pairSpace) (η : V) :
    SelectedRows s b B ends (fun _ => η) ↔ 2 ≤ rk (doubleRead B η) := by
  let A := fun i => vecMul η (s.H b B (slot (ends i)))
  have h := r.pair_rows (r.mate_eq B)
  have x : A 0 = vecMul η B.val := by
    change vecMul η (s.body (send r.F (r.panel b (slot 4)) B.val)) = _
    rw [panel_four,s.original h.1]
  have y : A 1 = vecMul η (r.mate B) := by
    change vecMul η (s.body (send r.F (r.panel b (slot 5)) B.val)) = _
    rw [panel_five,← r.mate_eq,s.original h.2]
  have w : Submodule.span ℂ (Set.range A) = LinearMap.range (doubleRead B η) := by
    rw [doubleRead,viewPair_range]
    change _ = ray (vecMul η B.val) ⊔ ray (vecMul η (r.mate B))
    rw [← x,← y]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact Submodule.mem_sup_left (in_ray _)
      exact Submodule.mem_sup_right (in_ray _)
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨0,rfl⟩))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨1,rfl⟩))
  change LinearIndependent ℂ A ↔ _
  rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin]
  change 2 = finrank ℂ (Submodule.span ℂ (Set.range A)) ↔ _
  rw [w]
  have c := (doubleRead B η).finrank_range_le
  rw [finrank_prod,finrank_self] at c
  exact ⟨fun e => e.le,fun h => le_antisymm h c⟩

namespace Arc
variable (f : Arc s)

theorem radial_hit (d : finrank ℂ r.E ≤ 3) (h : 2 ≤ finrank ℂ r.H) :
    ∃ t c, 2 ≤ rk (doubleRead (f.u t) c) := by
  by_contra! z
  have l (t) := combined_low (f.nz t) (fun c => Nat.le_of_lt_succ (z t c))
  let W := combined (f.u 0)
  have sub : r.H ≤ W := by
    rintro _ ⟨x,m,rfl⟩
    obtain ⟨u,e⟩ := f.onto ⟨x,m⟩
    let L := ((LinearMap.fst ℂ V V).comp r.E.subtype).comp (r.slice f.b)
    have k : scores f.u ≤ W.comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      exact locked f.trial.no d (f.nz t) (f.nz 0) (l t) (Submodule.mem_sup_left ⟨f.b,rfl⟩)
    have g : L u ∈ W := k (f.span.ge Submodule.mem_top)
    unfold L at g
    rw [LinearMap.comp_apply,e] at g
    exact g
  exact (by decide : ¬2 ≤ 1) (h.trans ((Submodule.finrank_mono sub).trans (l 0)))

include f in
theorem ends_open (d : finrank ℂ r.E ≤ 3) (h : 2 ≤ finrank ℂ r.H) :
    ∃ η, General (GoodRows s ends (fun _ => η)) := by
  obtain ⟨t,c,w⟩ := f.radial_hit d h
  exact ⟨c,row_open f.trial ⟨_,f.unique t,f.u t,f.finite t,f.nz t,(end_pair _ _ _ _).mpr w⟩⟩

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.end_pair
#print axioms Rank41.Extra.Arc.ends_open

import ExtraColumnCost

/-! # A nonzero radial row of reduced weight -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem Split.original (s : Split r) {M : Mat4} (h : vecMul r.y M = 0) :
    s.body (send r.F r.X M) = M := by
  have z := s.kills _ (r.in_real.mpr ⟨M,h,rfl⟩)
  change r.splitWord (send r.F r.X M - s.β (send r.F r.X M) • s.k) = M
  rw [z,zero_smul,sub_zero,r.splitWord_eq]

namespace Arc
variable (f : Arc s)

theorem extremes (t : ℂ) :
    f.response t 4 = (f.u t).val ∧ f.response t 5 = r.mate (f.u t) := by
  have h := r.pair_rows (r.mate_eq (f.u t))
  change s.body (send r.F (r.panel _ (slot 4)) _) = _ ∧
    s.body (send r.F (r.panel _ (slot 5)) _) = _
  rw [panel_four,panel_five,← r.mate_eq,s.original h.1,s.original h.2]
  exact ⟨rfl,rfl⟩

theorem cheap_row :
    ∃ i : Fin 6, wt i = 0 ∧ ∀ᶠ t : ℂ in cofinite, f.rowChoice t (i,none) ≠ 0 := by
  have exists_hit : ∃ t, f.u t ∉ r.onPlane f.b := by
    by_contra! h
    have le : scores f.u ≤ r.onPlane f.b :=
      Submodule.span_le.mpr (by rintro _ ⟨t,rfl⟩; exact h _)
    have d := Submodule.finrank_mono le
    rw [f.span,finrank_top,f.inf.dim] at d
    have k := actual_bound f.trial.no ((Submodule.finrank_le (actual r)).trans_lt f.trial.more)
    omega
  obtain ⟨t,h⟩ := exists_hit
  have u : f.rowChoice t (4,none) ≠ 0 ∨ f.rowChoice t (5,none) ≠ 0 := by
    by_contra! e
    apply h
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change (vecMul f.b (f.u t).val,vecMul f.b (r.mate (f.u t))) = (0,0)
    rw [← (f.extremes t).1,← (f.extremes t).2]
    exact Prod.ext e.1 e.2
  have reg (i : Fin 6) := (f.row_run (i,none)).choose_spec.curve
  rcases u with u|u
  · exact ⟨4,by decide,(reg _).generic_ne u⟩
  exact ⟨5,by decide,(reg _).generic_ne u⟩

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.cheap_row

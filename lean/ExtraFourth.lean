import ExtraOffers

/-! # Availability of the final row at a general parameter -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Arc
variable (f : Arc s)

theorem pick_cap (j : Pick) : f.weight j ≤ f.d + 1 := by
  have u : wt j.1 ≤ 1 := by unfold wt; split <;> decide
  unfold weight
  omega

theorem found {t : ℂ} {n m : ℕ} {ι : Type} [Fintype ι] (k : ι → Pick)
    (a : LinearIndependent ℂ (f.rowChoice t ∘ k)) (c : n < Fintype.card ι)
    (cost : ∀ i, f.weight (k i) ≤ m) : f.Offers t n m := by
  intro U h
  by_contra! bad
  have s : Submodule.span ℂ (Set.range (f.rowChoice t ∘ k)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact bad _ (cost i)
  have z := (Submodule.finrank_mono s).trans h
  rw [finrank_span_eq_card a] at z
  exact c.not_ge z

theorem fourth (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y) :
    ∀ᶠ t in cofinite, f.Offers t 3 (f.d+1) := by
  obtain ⟨a,h⟩ := f.spanning fp fq
  obtain ⟨k,η,g⟩ := Poles.choose_rows h
  let l := fun i => (k i,some (η i))
  obtain ⟨Q,q⟩ := f.matrix_run l
  have d := (run_det (M := f.layout l) (d := f.weight ∘ l) q).curve.generic_ne
    (a := a) (show (f.layout l a).det ≠ 0 from g)
  filter_upwards [d] with t e
  exact f.found l (Matrix.linearIndependent_cols_of_det_ne_zero e)
    (by decide) (fun _ => f.pick_cap _)

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.fourth

import ExtraEnds

/-! # Starting with both radial rows at reduced degree -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Arc
variable (f : Arc s)

theorem radial_best {η : V} (p : FirstPeak r f.b f.a)
    (q : GoodRows s ends (fun _ => η) f.b) :
    SelectedRows s f.b f.v ends (fun _ => f.a) := by
  obtain ⟨B,h,n,a⟩ := p
  have high := (end_pair _ _ _ _).mp (q.apply h n)
  have w := (end_pair s f.b B f.a).mpr (high.trans (a η))
  exact w.same h n f.inf.dim f.base f.nv

theorem first_pair (h : SelectedRows s f.b f.v ends (fun _ => f.a)) :
    ∀ᶠ t in cofinite, f.Group t 2 (2*(f.d-1)) := by
  let A (t : ℂ) (i : Fin 2) := vecMul f.a (f.response t (ends i))
  let v (i : Fin 2) := vecMul f.a (f.limit (ends i))
  have w (i : Fin 2) : wt (ends i) = 0 := by fin_cases i <;> decide
  have m (i) : Runs (fun t => A t i) f.d (v i) := by
    have u := (f.response_runs (ends i)).map (atRow f.a)
    rw [w,add_zero] at u
    exact u
  obtain ⟨x,hx⟩ := leading_free (p := A) (d := fun _ => f.d) m h
  filter_upwards [regular_independence (p := A) (d := fun _ => f.d) m hx] with t ht
  let j (i : Fin 2) : Pick := (ends i,none)
  refine ⟨j,?_,?_⟩
  · apply LinearIndependent.of_comp ((-t) • (LinearMap.id : V →ₗ[ℂ] V))
    have e : ((-t) • (LinearMap.id : V →ₗ[ℂ] V)) ∘ (f.rowChoice t ∘ j) = A t := by
      funext i
      have a : vecMul (f.a + t • f.b) (f.response t (ends i)) = 0 := f.killed _ _
      rw [add_vecMul,smul_vecMul] at a
      change (-t) • (vecMul f.b (f.response t (ends i))) = _
      rw [neg_smul,← eq_neg_of_add_eq_zero_left a]
    rwa [e]
  simp [j,weight,w]

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.radial_best
#print axioms Rank41.Extra.Arc.first_pair

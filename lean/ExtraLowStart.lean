import ExtraTouch

/-! # The constant radial member of the constrained frame remains visible -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s) (f : Arc s)

theorem low_start (h : SelectedRows s f.b f.v ends (fun _ => f.a)) :
    ∀ᶠ t in cofinite, f.takeRow t (p.base (f.a+t • f.b) 0) ≠ 0 := by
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
  have lin : LinearIndependent ℂ (f.rowChoice t ∘ j) := by
    apply LinearIndependent.of_comp ((-t) • (LinearMap.id : V →ₗ[ℂ] V))
    have e : ((-t) • (LinearMap.id : V →ₗ[ℂ] V)) ∘ (f.rowChoice t ∘ j) = A t := by
      funext i
      have a : vecMul (f.a + t • f.b) (f.response t (ends i)) = 0 := f.killed _ _
      rw [add_vecMul,smul_vecMul] at a
      change (-t) • (vecMul f.b (f.response t (ends i))) = _
      rw [neg_smul,← eq_neg_of_add_eq_zero_left a]
    rwa [e]

  intro z
  change f.takeRow t (p.aim (f.a+t • f.b) (slot 5)) = 0 at z
  rw [aim_at,map_sub,map_smul,sub_eq_zero] at z
  let q := p.ratio (r.panel (f.a+t • f.b) (slot 5))
  let c : Fin 2 → ℂ := ![-q,1]
  have d : ∑ i, c i • (f.rowChoice t ∘ j) i = 0 := by
    rw [Fin.sum_univ_two]
    change -q • f.takeRow t (slot 4) + (1:ℂ) • f.takeRow t (slot 5) = 0
    rw [neg_smul,one_smul,z]
    exact neg_add_cancel _
  exact one_ne_zero (Fintype.linearIndependent_iff.mp lin c d 1)

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.low_start

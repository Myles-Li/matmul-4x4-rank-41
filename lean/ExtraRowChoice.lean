import ExtraReduce

/-! # A degree saving for each row taken along the limiting normal -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


abbrev Pick := Fin 6 × Option V

namespace Arc
variable (f : Arc s)

def rowChoice (t : ℂ) (j : Pick) := vecMul (j.2.getD f.b) (f.response t j.1)

def weight (j : Pick) := f.d + wt j.1 - if j.2.isSome then 0 else 1

theorem row_run (j : Pick) : ∃ v, Runs (fun t => f.rowChoice t j) (f.weight j) v := by
  classical
  rcases j with ⟨i,_|η⟩
  · have h := (f.response_runs i).map (atRow f.b)
    have z : atRow f.b (f.limit i) = 0 := (s.H_row f.trial.g.cov f.trial.ready f.base _).2
    rw [z,show f.d + wt i = (f.d + wt i - 1) + 1 by have := f.degree; omega] at h
    exact h.lower
  simpa only [weight,Option.isSome_some,if_true,Nat.sub_zero] using
    (show ∃ v, Runs (fun t => f.rowChoice t (i,some η)) (f.d + wt i) v from
      ⟨_,(f.response_runs i).map (atRow η)⟩)

theorem row_lift (a : ℂ) (j : Pick) {z : ℂ → V} {n : ℕ} {v : V}
    (h : Runs z n v) (u : z a = 0) (m : f.d ≤ n) :
    ∃ w : ℂ → Words 40, ∃ l, Runs w (n + f.weight j - f.d) l ∧ w a = 0 ∧
      ∀ t, s.Z (f.u t) (w t) = s.effects.mkQ (vecMulVec (z t) (f.rowChoice t j)) := by
  rcases j with ⟨i,_|η⟩
  · have k := f.degree
    have h' : Runs z (n-1+1) v := by rwa [show n-1+1 = n by omega]
    obtain ⟨w,l,d,e,p⟩ := f.reduce a (by omega) h'
    have g := d.bilinear (LinearMap.mul ℂ (Words 40)) ((f.panel_runs i).map (read r))
    rw [show n-1 + wt i = n + f.weight (i,none) - f.d by simp only [weight,Option.isSome_none,Bool.false_eq_true,if_false]; omega] at g
    refine ⟨_,_,g,?_,fun t => p t i⟩
    rw [e,u,map_zero,map_zero,map_zero,LinearMap.zero_apply]
  have d := h.map ((read r).comp (r.surface η))
  have g := d.bilinear (LinearMap.mul ℂ (Words 40)) ((f.panel_runs i).map (read r))
  rw [show n + wt i = n + f.weight (i,some η) - f.d by
    simp only [weight,Option.isSome_some,if_true]; omega] at g
  refine ⟨_,_,g,?_,fun t => s.field f.trial.g.cov (f.finite t) η (z t) (slot i)⟩
  rw [u,map_zero,map_zero,LinearMap.zero_apply]

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.row_run
#print axioms Rank41.Extra.Arc.row_lift

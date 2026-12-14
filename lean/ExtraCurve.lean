import ExtraStable

/-! # Degrees of the physical components in the corrected family -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem shot_eq (g : r.Covered) (B : r.pairSpace) (x : T) :
    read r (r.panel b x) * word r B = r.shot b B x := by
  rw [read_scale,word_at,r.scale_x _ (r.panel_off g _ _),shot_apply]

namespace Arc
variable (f : Arc s)

def panel (t : ℂ) (i : Fin 6) := r.panel (f.a+t • f.b) (slot i)
def tip (i : Fin 6) := r.panel f.b (slot i)

theorem panel_runs (i : Fin 6) : Runs (fun t => f.panel t i) (wt i) (f.tip i) := by
  by_cases e : i.val < 4
  · have l : (slot i).2.1 = 0 := if_neg (by omega)
    have k : (slot i).2.2 = 0 := if_neg (by omega)
    simp only [wt,e,if_true,panel,tip,panel_apply,l,k,zero_smul,add_zero,
      surface_apply,vecMulVec_add,vecMulVec_smul,map_add,map_smul]
    exact Runs.succ _ (.const _)
  have h : i = 4 ∨ i = 5 := by omega
  rcases h with rfl|rfl
  · simp only [panel,tip,panel_four]; exact .const _
  · simp only [panel,tip,panel_five]; exact .const _

def response (t : ℂ) (i : Fin 6) := s.H (f.a + t • f.b) (f.u t) (slot i)
def limit (i : Fin 6) := s.H f.b f.v (slot i)

theorem response_runs (i : Fin 6) :
    Runs (fun t => f.response t i) (f.d + wt i) (f.limit i) := by
  have a := f.curve.map (word r)
  have b := (f.panel_runs i).map (read r)
  have c := (a.bilinear (LinearMap.mul ℂ (Words 40)) b).map s.body
  have e (t) : word r (f.u t) * read r (f.panel t i) =
      r.shot (f.a+t • f.b) (f.u t) (slot i) := by
    rw [mul_comm,panel,shot_eq f.trial.g.cov]
  have k : word r f.v * read r (f.tip i) = r.shot f.b f.v (slot i) := by
    rw [mul_comm,tip,shot_eq f.trial.g.cov]
  change Runs (fun t => s.body (word r (f.u t) * read r (f.panel t i))) _
    (s.body (word r f.v * read r (f.tip i))) at c
  simp only [e,k] at c
  exact c

theorem squares_runs (p : Poles.Pair) :
    Runs (fun t => Poles.squares r (f.a+t • f.b) p) (wt p.val.1 + wt p.val.2)
      (Poles.squares r f.b p) :=
  ((f.panel_runs p.val.1).map (read r)).bilinear (LinearMap.mul ℂ (Words 40))
    ((f.panel_runs p.val.2).map (read r))


theorem syn_runs (w : Words 40) :
    Runs (fun t => syn r (f.u t) w) f.d (syn r f.v w) :=
  (f.curve.map (syn r)).map (LinearMap.applyₗ w)

theorem killed (t : ℂ) (x : T) :
    vecMul (f.a+t • f.b) (s.H (f.a+t • f.b) (f.u t) x) = 0 :=
  (s.H_row f.trial.g.cov f.trial.ready (f.finite t) _).2

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.response_runs
#print axioms Rank41.Extra.Arc.squares_runs

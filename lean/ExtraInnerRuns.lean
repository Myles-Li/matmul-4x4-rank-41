import ExtraFaceFrame

/-! # Degree pattern of the four constrained images -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s)

def inner (b : V) (B : r.pairSpace) (i : Fin 4) := s.H b B (p.base b i)

theorem free_frame (b : V) (a : V) (i : Fin 4) :
    Runs (fun t : ℂ => r.panel (a+t • b) (p.base (a+t • b) i))
      (depth i) (r.panel b (p.base b i)) := by
  simp only [base,Function.comp_apply,p.aimed]
  apply Runs.map _ p.center
  cases i using Fin.cases with
  | zero => exact line_slot r a b 5
  | succ i =>
    change Runs (fun t : ℂ => r.panel (a+t • b) ((p.frame i).val,0,0)) 1
      (r.panel b ((p.frame i).val,0,0))
    simp only [panel_apply,zero_smul,add_zero,surface_apply,vecMulVec_add,vecMulVec_smul,
      map_add,map_smul]
    exact Runs.succ _ (.const _)

theorem inner_run (g : r.Covered) (a b : V) {u : ℂ → r.pairSpace} {d : ℕ}
    (m : Runs u d B) (i : Fin 4) :
    Runs (fun t : ℂ => p.inner (a+t • b) (u t) i) (d + depth i) (p.inner b B i) := by
  have l := (p.free_frame b a i).map (read r)
  have h := m.map (word r)
  have c := (l.bilinear (LinearMap.mul ℂ (Words 40)) h).map s.body
  rw [Nat.add_comm] at c
  change Runs (fun t => s.body (read r (r.panel (a+t • b) (p.base (a+t • b) i)) * word r (u t))) _
    (s.body (read r (r.panel b (p.base b i)) * word r B)) at c
  simp only [shot_eq g] at c
  exact c

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.inner_run

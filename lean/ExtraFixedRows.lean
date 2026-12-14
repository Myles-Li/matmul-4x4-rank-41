import ExtraCenterField

/-! # Column degrees for fixed choices of panel coordinates -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Arc
variable (f : Arc s)

open Face

def rowPrice (x : T) := f.d + movingCost x - 1

theorem fixed_panel (x : T) : ∃ y, Runs (fun t => r.panel (f.a+t • f.b) x)
    (movingCost x) (r.panel f.b y) := by
  by_cases e : head x = 0
  · refine ⟨x,?_⟩
    rw [movingCost,if_pos e]
    change x.1 = 0 at e
    simp only [panel_apply,e,map_zero,zero_add]
    exact .const _
  refine ⟨(x.1,0,0),?_⟩
  rw [movingCost,if_neg e]
  simp only [panel_apply,zero_smul,add_zero,surface_apply,vecMulVec_add,vecMulVec_smul,
    map_add,map_smul,add_right_comm (r.adjust (vecMulVec x.1 f.a)) (_ • _)]
  exact Runs.succ _ (.const _)

theorem fixed_row (x : T) : ∃ v, Runs (fun t => f.takeRow t x) (f.rowPrice x) v := by
  obtain ⟨y,h⟩ := f.fixed_panel x
  have c := (((f.curve.map (word r)).bilinear (LinearMap.mul ℂ (Words 40))
      (h.map (read r))).map s.body).map (atRow f.b)
  have e (B : r.pairSpace) (b : V) (z : T) : word r B * read r (r.panel b z) =
      r.shot b B z := by rw [mul_comm,shot_eq f.trial.g.cov]
  change Runs (fun t => atRow f.b (s.body
    (word r (f.u t) * read r (r.panel (f.a+t • f.b) x)))) _
    (atRow f.b (s.body (word r f.v * read r (r.panel f.b y)))) at c
  simp only [e] at c
  have z : atRow f.b (s.body (r.shot f.b f.v y)) = 0 :=
    (s.H_row f.trial.g.cov f.trial.ready f.base _).2
  rw [z,show f.d + movingCost x = f.rowPrice x + 1 by
    unfold rowPrice; have := f.degree; omega] at c
  exact c.lower

def table (k : Fin 4 → T) (t : ℂ) : Mat4 := Matrix.of fun i j => f.takeRow t (k j) i

theorem table_runs (k : Fin 4 → T) : ∃ Q : Mat4,
    ∀ i j, Runs (fun t => f.table k t i j) (f.rowPrice (k j)) (Q i j) := by
  choose v h using fun j => f.fixed_row (k j)
  exact ⟨Matrix.of fun i j => v j i,fun i j => (h j).map (LinearMap.proj i)⟩

theorem table_det {k : Fin 4 → T} {a : ℂ} (h : LinearIndependent ℂ (f.takeRow a ∘ k)) :
    (f.table k a).det ≠ 0 := by
  have e : f.table k a = (Pi.basisFun ℂ (Fin 4)).toMatrix (f.takeRow a ∘ k) := by
    ext i j
    simp [table,Basis.toMatrix_apply]
  rw [e]
  exact volume_ne (Pi.basisFun ℂ (Fin 4)) h

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.table_runs
#print axioms Rank41.Extra.Arc.table_det

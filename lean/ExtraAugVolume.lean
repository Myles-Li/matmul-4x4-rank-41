import ExtraPartPos

/-! # Odd degree of the augmented determinant -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s) (f : Arc s)

theorem aug_curve (c w x : V) : Curve (fun t => extended (p.augmented f c w t) x) := by
  let a (i : Fin 4) := f.d + depth i
  let d : Fin 6 → ℕ := Fin.cons 0 (Fin.cons 0 a)
  let v := augment w (fun i => Poles.rowsAt c f.b (p.atTop f i))
  have k (i : Fin 6) : Runs (fun t => p.augmented f c w t i) (d i) (v i) := by
    cases i using Fin.cases with
    | zero => exact .const _
    | succ i =>
      cases i using Fin.cases with
      | zero => exact .const _
      | succ i =>
        simp only [augmented,augment,d,v,Fin.cons_succ]
        exact (p.uniform f i).map _
  exact (appended rowBasis (p := p.augmented f c w) k (appendPair x)).curve

theorem row_scaled (c : V) (t : ℂ) (i : Fin 4) :
    scaleSecond t (Poles.rowsAt c f.b (p.panelRows f t i)) =
      Poles.rowsAt c (-f.a) (p.panelRows f t i) := by
  refine Prod.ext rfl ?_
  change t • vecMul f.b (p.panelRows f t i) = vecMul (-f.a) (p.panelRows f t i)
  have e : vecMul (f.a + t • f.b) (p.panelRows f t i) = 0 := f.killed _ _
  rw [add_vecMul,smul_vecMul] at e
  rw [neg_vecMul,eq_neg_of_add_eq_zero_right e]

theorem aug_runs (c w x : V) :
    Runs (fun t : ℂ => t^4 * extended (p.augmented f c w t) x)
      (4*f.d+5) (extended (p.upper f c w) x) := by
  let δ (j : Fin 2) := if j = 0 then (0 : ℕ) else 1
  have dδ : ∑ j, δ j = 1 := by simp [δ,Fin.sum_univ_two]
  have h (j : Fin 2) : Runs (fun t => scaleSecond t (appendPair x j)) (δ j)
      (appendPair x j) := by
    fin_cases j
    · simpa [δ,scaleSecond,appendPair] using Runs.const ((x,0) : TwoRows)
    simpa [δ,scaleSecond,appendPair] using Runs.succ (0 : TwoRows) (Runs.const ((0,x) : TwoRows))

  have k (i : Fin 6) : Runs (fun t => scaleSecond t (p.augmented f c w t i))
      (padRank f.d i) (p.upper f c w i) := by
    have h_zero (y : V) : Runs (fun t => scaleSecond t (y,0)) 0 (y,0) := by
      simpa [scaleSecond] using Runs.const ((y,0) : TwoRows)
    have h_one (y : V) : Runs (fun t => scaleSecond t (0,y)) 1 (0,y) := by
      simpa [scaleSecond] using Runs.succ (0 : TwoRows) (Runs.const ((0,y) : TwoRows))
    cases i using Fin.cases with
    | zero => exact h_zero w
    | succ i =>
      cases i using Fin.cases with
      | zero => exact h_one w
      | succ i =>
        simp only [augmented,upper,augment,padRank,Fin.cons_succ,p.row_scaled]
        exact (p.uniform f i).map _
  have q := joined_det rowBasis (p := fun t => scaleSecond t ∘ p.augmented f c w t)
    (q := fun t => scaleSecond t ∘ appendPair x) (d := padRank f.d) (e := δ)
    (v := p.upper f c w) (w := appendPair x) k h
  have eq (t : ℂ) : Sum.elim (scaleSecond t ∘ p.augmented f c w t) (scaleSecond t ∘ appendPair x) =
      scaleSecond t ∘ (Sum.elim (p.augmented f c w t) (appendPair x)) := by
    funext i
    cases i <;> rfl
  simp only [eq,Basis.det_comp,scaleSecond_det,dδ,sum_pad] at q
  exact q

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.aug_runs

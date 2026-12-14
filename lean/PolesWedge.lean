import PolesParity

/-! # An odd degree for the determinant of the six physical matrices -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


abbrev rowDeg (d : ℕ) (i : Fin 6) := d + wt i

theorem rowDeg_sum (d : ℕ) : ∑ i, rowDeg d i = 6*d + 4 := by
  have h : ∑ i, wt i = 4 := by decide
  unfold rowDeg
  rw [Finset.sum_add_distrib,h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul]

namespace Family
variable (f : Family r)

def pos (c : V) (t : ℂ) (i : Fin 6) : TwoRows := rowsAt c f.b (f.response t i)
def top (c : V) (i : Fin 6) : TwoRows := rowsAt c (-f.a) (f.limit i)

theorem pos_curve (c x : V) : Curve (fun t => extended (f.pos c t) x) :=
  (appended rowBasis (p := f.pos c) (v := fun i => rowsAt c f.b (f.limit i))
    (d := rowDeg f.d) (fun i => (f.response_runs i).map (rowsAt c f.b)) (appendPair x)).curve

theorem changed (c : V) (t : ℂ) (i : Fin 6) :
    scaleSecond t (f.pos c t i) = rowsAt c (-f.a) (f.response t i) := by
  refine Prod.ext rfl ?_
  change t • vecMul f.b (f.response t i) = vecMul (-f.a) (f.response t i)
  have e : vecMul (f.a + t • f.b) (f.response t i) = 0 := (f.finite t).killed (slot i)
  rw [add_vecMul,smul_vecMul] at e
  rw [neg_vecMul,eq_neg_of_add_eq_zero_right e]

theorem volume_runs (c x : V) :
    Runs (fun t : ℂ => t^4 * extended (f.pos c t) x) (6*f.d+5) (extended (f.top c) x) := by
  let δ (j : Fin 2) := if j = 0 then (0 : ℕ) else 1
  have dδ : ∑ j, δ j = 1 := by simp [δ,Fin.sum_univ_two]
  have h (j : Fin 2) : Runs (fun t => scaleSecond t (appendPair x j)) (δ j)
      (appendPair x j) := by
    fin_cases j
    · simpa [δ,scaleSecond,appendPair] using Runs.const ((x,0) : TwoRows)
    simpa [δ,scaleSecond,appendPair] using Runs.succ (0 : TwoRows) (Runs.const ((0,x) : TwoRows))
  have k (i : Fin 6) : Runs (fun t => scaleSecond t (f.pos c t i))
      (rowDeg f.d i) (f.top c i) := by
    simp only [f.changed]
    exact (f.response_runs i).map (rowsAt c (-f.a))
  have q := joined_det rowBasis (p := fun t => scaleSecond t ∘ f.pos c t)
    (q := fun t => scaleSecond t ∘ appendPair x) (d := rowDeg f.d) (e := δ)
    (v := f.top c) (w := appendPair x) k h
  have eq (t : ℂ) : Sum.elim (scaleSecond t ∘ f.pos c t) (scaleSecond t ∘ appendPair x) =
      scaleSecond t ∘ (Sum.elim (f.pos c t) (appendPair x)) := by
    funext i
    cases i <;> rfl
  simp only [eq,Basis.det_comp,scaleSecond_det,dδ,rowDeg_sum] at q
  exact q

end Family

end Rank41.Poles

#print axioms Rank41.Poles.Family.volume_runs


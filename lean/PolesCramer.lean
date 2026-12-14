import PolesNeed

/-! # Cofactor lifts of the four output rows -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


theorem run_pi {ι : Type} [Fintype ι] [DecidableEq ι] {f : ℂ → ι → ℂ}
    {d : ℕ} {v : ι → ℂ} (c : ∀ i, Runs (fun t => f t i) d (v i)) : Runs f d v := by
  let e (i : ι) : ℂ →ₗ[ℂ] ι → ℂ := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (Pi.single i 1)
  have k (x : ι → ℂ) : ∑ i, e i (x i) = x := by
    funext j
    simp [e,Finset.sum_apply,Pi.single_apply]
  have m := run_sum Finset.univ (f := fun i t => e i (f t i)) (v := fun i => e i (v i))
    (d := d) (fun i _ => (c i).map (e i))
  simpa only [k] using m

def costs (d : ℕ) (k : Fin 4 → Fin 6) (i : Fin 4) := d + wt (k i)

theorem costs_le (d : ℕ) (k : Fin 4 → Fin 6) :
    ∑ i, costs d k i ≤ 4*d+4 := by
  have a : ∑ i, costs d k i ≤ ∑ _ : Fin 4, (d+1) := by
    apply Finset.sum_le_sum
    intro i _
    unfold costs wt
    split <;> omega
  simpa [mul_add] using a

def changeCost (d : ℕ) (k : Fin 4 → Fin 6) (j i : Fin 4) :=
  if i = j then d else costs d k i

theorem change_cost (d : ℕ) (k : Fin 4 → Fin 6) (j : Fin 4) :
    (∑ i, changeCost d k j i) + wt (k j) = ∑ i, costs d k i := by
  conv_rhs =>
    arg 2
    ext i
    rw [show costs d k i = changeCost d k j i + if i = j then wt (k j) else 0 from by
      by_cases h : i = j <;> simp [h,changeCost,costs]]
  rw [Finset.sum_add_distrib]
  simp

def cofactor (P W : Mat4) (j : Fin 4) : V := fun i => P.cramer (W.row i) j

theorem cofactor_total (P W : Mat4) :
    ∑ j, vecMulVec (cofactor P W j) (P.col j) = P.det • W := by
  ext i k
  have e := congrFun (P.mulVec_cramer (W.row i)) k
  simp only [Matrix.sum_apply,vecMulVec_apply,cofactor,Matrix.col_apply,
    Matrix.smul_apply]
  simpa only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,Matrix.row_apply,mul_comm] using e

theorem cofactor_zero (P : Mat4) (j : Fin 4) : cofactor P 0 j = 0 := by
  funext i
  change P.cramer 0 j = 0
  rw [map_zero]
  rfl

theorem cofactor_runs {P W : ℂ → Mat4} {Q B : Mat4} {d : ℕ} {k : Fin 4 → Fin 6}
    (p : ∀ i j, Runs (fun t => P t i j) (costs d k j) (Q i j))
    (w : Runs W d B) (j : Fin 4) :
    Runs (fun t => cofactor (P t) (W t) j) (∑ i, changeCost d k j i) (cofactor Q B j) := by
  apply run_pi
  intro i
  simp only [cofactor,Matrix.cramer_apply]
  apply run_det
  intro l a
  by_cases e : a = j
  · subst a
    simp only [Matrix.updateCol_self,changeCost,if_true]
    exact w.map (⟨⟨fun M => M i l,fun _ _ => rfl⟩,fun _ _ => rfl⟩ : Mat4 →ₗ[ℂ] ℂ)
  simp only [Matrix.updateCol_ne e,changeCost,if_neg e]
  exact p _ _

end Rank41.Poles

#print axioms Rank41.Poles.cofactor_total
#print axioms Rank41.Poles.cofactor_runs


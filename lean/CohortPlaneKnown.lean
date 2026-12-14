import CohortPlaneCoefficient

/-! # All coefficients of a regular direction are visible on its support -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


variable {d : Chart t} {Z : Tensor 40} {s : Finset (Fin 40)}

theorem Chart.Regular.knows (p : d.Regular Z) (a : Shares r Z s) :
    muted t d.j ≤ known t s := by
  intro u h
  refine known_iff.mpr ⟨h.1,fun v => ?_⟩
  obtain ⟨M,b⟩ := p.fill (R := (dotLeft v).smulRight u)
    (fun c => (muted t d.j).smul_mem _ h)
  have e : stack M.val Z = u.1 v := by
    rw [stack_rows]
    conv_rhs => rw [← coord_sum v,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← b,LinearMap.smulRight_apply,Prod.smul_fst,LinearMap.smul_apply,map_smul]
    change (v ⬝ᵥ Seven.axis i) • _ = _
    simp [Seven.axis]
  rw [← e]
  exact a.stack_mem t.cov M

theorem budget_of_full (p : d.Regular Z) (a : Shares r Z s)
    (l : (known t s).map (signal 40 d.j) = ⊤) : Budget r.F s := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  let _ := finite_part (known t s)
  apply budget_of_eq d.toSystem a.anchors
  have h := Twv.balance (known t s) (signal 40 d.j)
  rw [l,finrank_top,dimV] at h
  have f : muted t d.j ≤ known t s ⊓ LinearMap.ker (signal 40 d.j) :=
    le_inf (p.knows a) inf_le_right
  have k := Submodule.finrank_mono f
  rw [p.plane] at k
  apply Submodule.eq_of_le_of_finrank_le inf_le_left
  rw [t.dim_slice d.two d.wide,← t.dim_piece,d.live,d.loss]
  exact (show ∀ b c : ℕ, 4+b=c → 2≤b → 2+2+2≤c by intros;omega) _ _ h k

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Regular.knows
#print axioms Rank41.Ten.budget_of_full

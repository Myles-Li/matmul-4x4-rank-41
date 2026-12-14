import ExtraInnerRuns

/-! # Completing the constrained frame by two fixed rows -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


def augment (w : V) (u : Fin 4 → TwoRows) : Fin 6 → TwoRows :=
  Fin.cons (w,0) (Fin.cons (0,w) u)

def padRank (d : ℕ) : Fin 6 → ℕ :=
  Fin.cons 0 (Fin.cons 1 (fun i => d + Face.depth i))

theorem sum_pad (d : ℕ) : ∑ i, padRank d i = 4*d+4 := by
  simp [padRank,Fin.sum_univ_succ,Face.depth]
  omega

theorem augment_free {v w : V} (n : v ⬝ᵥ w = 1) {u : Fin 4 → TwoRows}
    (h : LinearIndependent ℂ u) (k : ∀ i, project v (u i) = 0) :
    LinearIndependent ℂ (augment w u) := by
  have m : Submodule.span ℂ (Set.range u) ≤ LinearMap.ker (project v) :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact k i)
  have a : (0,w) ∉ Submodule.span ℂ (Set.range u) := by
    intro d
    have e := congrFun (LinearMap.mem_ker.mp (m d)) 1
    change v ⬝ᵥ w = 0 at e
    exact one_ne_zero (n.symm.trans e)
  have l : Submodule.span ℂ (Set.range (Fin.cons (0,w) u : Fin 5 → TwoRows)) ≤
      LinearMap.ker ((dotLeft v).comp (LinearMap.fst ℂ V V)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact dotProduct_zero v
    | succ i => rw [Fin.cons_succ]; exact congrFun (k i) 0
  apply (h.finCons a).finCons
  intro d
  have e : v ⬝ᵥ w = 0 := l d
  exact one_ne_zero (n.symm.trans e)

theorem augment_kill {v w : V} (n : w ⬝ᵥ v = 0) {u : Fin 4 → TwoRows}
    (k : ∀ i, project v (u i) = 0) : ∀ i, project v (augment w u i) = 0 := by
  intro i
  unfold augment
  rw [dotProduct_comm] at n
  cases i using Fin.cases with
  | zero => ext j; fin_cases j <;> simp [Poles.project,show dotLeft v w = 0 from n]
  | succ i =>
    rw [Fin.cons_succ]
    cases i using Fin.cases with
    | zero => ext j; fin_cases j <;> simp [Poles.project,show dotLeft v w = 0 from n]
    | succ i => rw [Fin.cons_succ]; exact k i

end Rank41.Extra

#print axioms Rank41.Extra.augment_free
#print axioms Rank41.Extra.augment_kill

import ExtraPositions

/-! # The moving volume and a prospective normal vector -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r}

namespace Arc
variable (f : Arc s)

def pos (c : V) (t : ℂ) (i : Fin 6) : TwoRows := Poles.rowsAt c f.b (f.response t i)
def top (c : V) (i : Fin 6) : TwoRows := Poles.rowsAt c (-f.a) (f.limit i)

theorem pos_curve (c x : V) : Curve (fun t => extended (f.pos c t) x) :=
  (appended rowBasis (p := f.pos c) (v := fun i => Poles.rowsAt c f.b (f.limit i))
    (d := rowDeg f.d) (fun i => (f.response_runs i).map (Poles.rowsAt c f.b)) (appendPair x)).curve

theorem changed (c : V) (t : ℂ) (i : Fin 6) :
    scaleSecond t (f.pos c t i) = Poles.rowsAt c (-f.a) (f.response t i) := by
  refine Prod.ext rfl ?_
  change t • vecMul f.b (f.response t i) = vecMul (-f.a) (f.response t i)
  have e : vecMul (f.a + t • f.b) (f.response t i) = 0 := f.killed t (slot i)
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
    exact (f.response_runs i).map (Poles.rowsAt c (-f.a))
  have q := joined_det rowBasis (p := fun t => scaleSecond t ∘ f.pos c t)
    (q := fun t => scaleSecond t ∘ appendPair x) (d := rowDeg f.d) (e := δ)
    (v := f.top c) (w := appendPair x) k h
  have eq (t : ℂ) : Sum.elim (scaleSecond t ∘ f.pos c t) (scaleSecond t ∘ appendPair x) =
      scaleSecond t ∘ (Sum.elim (f.pos c t) (appendPair x)) := by
    funext i
    cases i <;> rfl
  simp only [eq,Basis.det_comp,scaleSecond_det,dδ,rowDeg_sum] at q
  exact q

theorem normal_section (h : ∀ t, ¬SpansRows (f.response t)) :
    ∃ (u : ℂ → V) (v : V) (d : ℕ), Runs u d v ∧ v ≠ 0 ∧ (∀ t, u t ≠ 0) ∧
      (∀ t i, f.response t i *ᵥ u t = 0) ∧ ∀ i, f.limit i *ᵥ v = 0 := by
  let A (t : ℂ) := LinearMap.pi (fun i => (f.response t i).mulVecLin)
  have w (x : V) : Curve (fun t => A t x) := by
    refine ⟨f.d+2,0,run_vector ?_⟩
    intro i
    exact ((f.response_runs i).map (atCol x)).pad (by unfold wt; split <;> omega)
  have bad : ∀ᶠ t in cofinite, ¬ Function.Injective (A t) := by
    apply Eventually.of_forall
    intro t j
    exact h t fun x e => j (show A t x = A t 0 by rw [map_zero]; exact funext e)
  obtain ⟨u,d,v,k,n,q,e⟩ := primitive w bad
  refine ⟨u,v,d,k,n,q,fun t i => congrFun (e t) i,?_⟩
  intro i
  have a := (f.response_runs i).bilinear applyMat k
  exact a.vanishing (Eventually.of_forall fun t => congrFun (e t) i)

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.volume_runs
#print axioms Rank41.Extra.Arc.normal_section

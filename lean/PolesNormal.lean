import PolesWedge

/-! # A primitive normal to the six physical inputs -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Filter
theorem run_vector {X ι : Type} [AddCommGroup X] [Module ℂ X] [Fintype ι] [DecidableEq ι]
    {f : ℂ → ι → X} {d : ℕ} {v : ι → X} (c : ∀ i, Runs (fun t => f t i) d (v i)) :
    Runs f d v := by
  let e (i : ι) : X →ₗ[ℂ] ι → X := LinearMap.single ℂ (fun _ => X) i
  have k (x : ι → X) : ∑ i, e i (x i) = x := by
    funext j
    simp [e,Finset.sum_apply,Pi.single_apply]
  have m := run_sum Finset.univ (f := fun i t => e i (f t i)) (v := fun i => e i (v i))
    (d := d) (fun i _ => (c i).map (e i))
  simpa only [k] using m

theorem run_pow {f : ℂ → ℂ} {d : ℕ} {c : ℂ} (h : Runs f d c) (n : ℕ) :
    Runs (fun t => (f t)^n) (n*d) (c^n) := by
  induction n with
  | zero => simpa using Runs.const (1 : ℂ)
  | succ n ih =>
    rw [Nat.succ_mul]
    simpa only [pow_succ,smul_eq_mul] using ih.smul h

theorem run_square {f : ℂ → V} {d : ℕ} {v : V} (h : Runs f d v) (x : V) :
    Runs (fun t => (f t ⬝ᵥ x)^2) (2*d) ((v ⬝ᵥ x)^2) := by
  have a : Runs (fun t => f t ⬝ᵥ x) d (v ⬝ᵥ x) := by
    simp only [dotProduct_comm _ x]
    exact h.map (dotLeft x)
  exact run_pow a 2

theorem run_four : Runs (fun t : ℂ => t^4) 4 1 := by
  have h : Runs (fun t : ℂ => t) 1 1 := by simpa using Runs.succ (0 : ℂ) (Runs.const (1 : ℂ))
  simpa using run_pow h 4

namespace Family
variable (f : Family r)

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

end Family

end Rank41.Poles

#print axioms Rank41.Poles.Family.normal_section


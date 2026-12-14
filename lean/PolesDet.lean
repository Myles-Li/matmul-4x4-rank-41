import PolesRegular

/-! # Horner bounds for determinants and products -/

noncomputable section
namespace Rank41.Poles
open Module Motion Extn Filter


open Matrix
variable {X : Type} [AddCommGroup X] [Module ℂ X] {ι : Type}

theorem run_sum (s : Finset ι) {f : ι → ℂ → X} {d : ℕ} {v : ι → X}
    (h : ∀ i ∈ s, Runs (f i) d (v i)) :
    Runs (fun t => ∑ i ∈ s, f i t) d (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Runs.zero (X := X) d)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem run_product (s : Finset ι) {f : ι → ℂ → ℂ} {d : ι → ℕ} {v : ι → ℂ}
    (h : ∀ i ∈ s, Runs (f i) (d i) (v i)) :
    Runs (fun t => ∏ i ∈ s, f i t) (∑ i ∈ s, d i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Runs.const (1 : ℂ)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).smul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Fintype ι] [DecidableEq ι]

theorem run_det {M : ℂ → Matrix ι ι ℂ} {d : ι → ℕ} {N : Matrix ι ι ℂ}
    (h : ∀ i j, Runs (fun t => M t i j) (d j) (N i j)) :
    Runs (fun t => (M t).det) (∑ i, d i) N.det := by
  simp only [Matrix.det_apply']
  apply run_sum
  intro σ _
  simpa only [LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul] using
    (run_product Finset.univ (f := fun i t => M t (σ i) i) (v := fun i => N (σ i) i)
      (d := d) (fun i _ => h _ _)).map
      (((Equiv.Perm.sign σ : ℤ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))

theorem run_det_row {M : ℂ → Matrix ι ι ℂ} {d : ι → ℕ} {N : Matrix ι ι ℂ}
    (h : ∀ i j, Runs (fun t => M t i j) (d i) (N i j)) :
    Runs (fun t => (M t).det) (∑ i, d i) N.det := by
  simpa only [det_transpose] using run_det (M := fun t => (M t).transpose)
    (N := N.transpose) (d := d) (fun i j => h j i)

theorem run_basis (b : Basis ι ℂ X) {u : ℂ → ι → X} {d : ι → ℕ} {v : ι → X}
    (h : ∀ i, Runs (fun t => u t i) (d i) (v i)) :
    Runs (fun t => b.det (u t)) (∑ i, d i) (b.det v) := by
  simp only [Basis.det_apply]
  apply run_det
  intro i j
  exact (h j).map (b.coord i)

end Rank41.Poles

#print axioms Rank41.Poles.run_product
#print axioms Rank41.Poles.run_det
#print axioms Rank41.Poles.run_basis


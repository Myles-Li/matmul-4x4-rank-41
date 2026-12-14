import PolesBlock

/-! # Independence and degrees on a moving family -/

noncomputable section
namespace Rank41.Poles
open Module Motion Extn Filter


open Matrix
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem volume_inj (b : Basis ι ℂ X) {p : ι → X} (h : b.det p ≠ 0) :
    LinearIndependent ℂ p := by
  rw [Basis.det_apply] at h
  apply LinearIndependent.of_comp (LinearMap.pi (fun i => b.coord i))
  exact Matrix.linearIndependent_cols_of_det_ne_zero h

theorem regular_independence {p : ℂ → ι → X} {v : ι → X} {d : ι → ℕ}
    (r : ∀ i, Runs (fun t => p t i) (d i) (v i))
    {a : ℂ} (h : LinearIndependent ℂ (p a)) :
    ∀ᶠ t in cofinite, LinearIndependent ℂ (p t) := by
  obtain ⟨f,hf⟩ := coordinates h
  let M (t : ℂ) : Matrix ι ι ℂ := Matrix.of (fun i j => f i (p t j))
  let N : Matrix ι ι ℂ := Matrix.of (fun i j => f i (v j))
  have m : M a = 1 := by
    ext i j
    exact (hf i j).trans Matrix.one_apply.symm
  have c := run_det (M := M) (N := N) (d := d) (fun i j => (r j).map (f i))
  filter_upwards [c.curve.generic_ne (a := a) (by rw [m,det_one]; exact one_ne_zero)]
    with t ht
  exact LinearIndependent.of_comp (LinearMap.pi f) (Matrix.linearIndependent_cols_of_det_ne_zero ht)

theorem nonzero_generic {f : ℂ → X} {d : ℕ} {v : X} (r : Runs f d v) (n : v ≠ 0) :
    ∀ᶠ t in cofinite, f t ≠ 0 := by
  by_cases h : ∀ t, f t = 0
  · exact False.elim (n (r.vanishing (Eventually.of_forall h)))
  push Not at h
  obtain ⟨a,ha⟩ := h
  exact r.curve.generic_ne (a := a) ha

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem joined_runs {p : ℂ → ι → X} {q : ℂ → κ → X} {v : ι → X} {w : κ → X}
    {d : ι → ℕ} {e : κ → ℕ}
    (h : ∀ i, Runs (fun t => p t i) (d i) (v i))
    (k : ∀ i, Runs (fun t => q t i) (e i) (w i)) (i : ι ⊕ κ) :
    Runs (fun t => Sum.elim (p t) (q t) i) (Sum.elim d e i) (Sum.elim v w i) := by
  cases i with
  | inl j => exact h j
  | inr j => exact k j

theorem joined_det (b : Basis (ι ⊕ κ) ℂ X) {p : ℂ → ι → X} {q : ℂ → κ → X}
    {v : ι → X} {w : κ → X} {d : ι → ℕ} {e : κ → ℕ}
    (h : ∀ i, Runs (fun t => p t i) (d i) (v i))
    (k : ∀ i, Runs (fun t => q t i) (e i) (w i)) :
    Runs (fun t => b.det (Sum.elim (p t) (q t))) ((∑ i, d i) + ∑ i, e i)
      (b.det (Sum.elim v w)) := by
  have j := run_basis b (u := fun t => Sum.elim (p t) (q t)) (v := Sum.elim v w)
    (d := Sum.elim d e) (joined_runs h k)
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using j

theorem appended (b : Basis (ι ⊕ κ) ℂ X) {p : ℂ → ι → X}
    {v : ι → X} {d : ι → ℕ} (h : ∀ i, Runs (fun t => p t i) (d i) (v i)) (w : κ → X) :
    Runs (fun t => b.det (Sum.elim (p t) w)) (∑ i, d i)
      (b.det (Sum.elim v w)) := by
  simpa only [Finset.sum_const_zero,add_zero] using joined_det b
    (q := fun _ => w) (e := fun _ => 0) (w := w) h (fun i => Runs.const _)

end Rank41.Poles

#print axioms Rank41.Poles.volume_inj
#print axioms Rank41.Poles.regular_independence
#print axioms Rank41.Poles.appended


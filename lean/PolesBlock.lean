import PolesDet

/-! # Determinants of complementary families -/

noncomputable section
namespace Rank41.Poles
open Module Motion Extn Filter


open Matrix

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem coordinates {p : ι → X} (h : LinearIndependent ℂ p) :
    ∃ f : ι → X →ₗ[ℂ] ℂ, ∀ i j, f i (p j) = if i = j then 1 else 0 := by
  let l : (ι → ℂ) →ₗ[ℂ] X := ∑ i, (LinearMap.proj i).smulRight (p i)
  have e (v : ι → ℂ) : l v = ∑ i, v i • p i := by
    simp [l,LinearMap.sum_apply]
  have a : Function.Injective l := (injective_iff_map_eq_zero _).mpr fun v hv => by
    rw [e] at hv
    exact funext (Fintype.linearIndependent_iff.mp h v hv)
  obtain ⟨L,k⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr a)
  have j (i : ι) : L (p i) = Pi.single i 1 := by
    have t := LinearMap.congr_fun k (Pi.single i 1)
    simpa [e,Pi.single_apply,ite_smul] using t
  exact ⟨fun i => (LinearMap.proj i).comp L,fun i k => by
    simp [j,Pi.single_apply]⟩

omit [DecidableEq ι] in
theorem synthesis (b : Basis ι ℂ X) (f : ι → X →ₗ[ℂ] ℂ) (p : ι → X) :
    Matrix.of (fun i j => f i (b j)) * b.toMatrix p =
      Matrix.of (fun i j => f i (p j)) := by
  ext i j
  have h := congrArg (f i) (b.sum_repr (p j))
  simpa only [Matrix.mul_apply,Matrix.of_apply,Basis.toMatrix_apply,map_sum,map_smul,
    smul_eq_mul,mul_comm] using h

theorem volume_ne (b : Basis ι ℂ X) {p : ι → X} (h : LinearIndependent ℂ p) :
    b.det p ≠ 0 := by
  obtain ⟨f,hf⟩ := coordinates h
  rw [Basis.det_apply]
  apply Matrix.det_ne_zero_of_left_inverse (B := Matrix.of fun i j => f i (b j))
  rw [synthesis]
  ext i j
  rw [Matrix.of_apply,hf,Matrix.one_apply]

theorem complementary (b : Basis (ι ⊕ κ) ℂ X) (z : Basis κ ℂ Y)
    {p : ι → X} (hp : LinearIndependent ℂ p) (D : X →ₗ[ℂ] Y)
    (kill : ∀ i, D (p i) = 0) :
    ∃ a : ℂ, ∀ w : κ → X, a * b.det (Sum.elim p w) = z.det (D ∘ w) := by
  obtain ⟨f,e⟩ := coordinates hp
  let F : ι ⊕ κ → X →ₗ[ℂ] ℂ := Sum.elim f (fun j => (z.coord j).comp D)
  refine ⟨(Matrix.of (fun i j => F i (b j))).det,?_⟩
  intro w
  have eq : Matrix.of (fun i j => F i (Sum.elim p w j)) =
      Matrix.fromBlocks 1 (Matrix.of (fun i j => f i (w j))) 0 (z.toMatrix (D ∘ w)) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact (e i j).trans Matrix.one_apply.symm
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        change z.coord i (D (p j)) = 0
        rw [kill,map_zero]
      | inr j => rfl
  rw [Basis.det_apply,Basis.det_apply,← Matrix.det_mul,synthesis,eq,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]

omit [DecidableEq ι] [DecidableEq κ] in
theorem joined_independent {p : ι → X} {w : κ → X} {D : X →ₗ[ℂ] Y}
    (hp : LinearIndependent ℂ p) (kill : ∀ i, D (p i) = 0)
    (h : LinearIndependent ℂ (D ∘ w)) :
    LinearIndependent ℂ (Sum.elim p w) := by
  rw [Fintype.linearIndependent_iff]
  intro f e
  rw [Fintype.sum_sum_type] at e
  simp only [Sum.elim_inl,Sum.elim_inr] at e
  have a := congrArg D e
  simp only [map_add,map_sum,map_smul,kill,smul_zero,Finset.sum_const_zero,
    zero_add,map_zero] at a
  have l (i) : f (.inr i) = 0 := Fintype.linearIndependent_iff.mp h
    (fun j => f (.inr j)) a i
  simp only [l,zero_smul,Finset.sum_const_zero,add_zero] at e
  rintro (i|i)
  · exact Fintype.linearIndependent_iff.mp hp (fun j => f (.inl j)) e i
  · exact l i

end Rank41.Poles

#print axioms Rank41.Poles.volume_ne
#print axioms Rank41.Poles.complementary
#print axioms Rank41.Poles.joined_independent


import PolesBudget

/-! # Local completion at a rank loss of one -/

noncomputable section
namespace Rank41.Poles
open Module Motion Extn Filter


variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {ι : Type} [Fintype ι]

def DivAt (g f : ℂ → ℂ) (a : ℂ) := ∃ r s : ℂ → ℂ, Curve r ∧ Curve s ∧ r a ≠ 0 ∧
  ∀ᶠ t in cofinite, g t * r t = f t * s t

theorem DivAt.self (g : ℂ → ℂ) (a : ℂ) : DivAt g g a :=
  ⟨_,_,Curve.const 1,Curve.const 1,one_ne_zero,Eventually.of_forall fun _ => rfl⟩

theorem DivAt.multiply {g f h : ℂ → ℂ} {a : ℂ} (p : DivAt g f a) (k : Curve h) :
    DivAt (fun t => g t * h t) f a := by
  obtain ⟨r,s,u,v,n,e⟩ := p
  refine ⟨r,_,u,v.smul k,n,?_⟩
  filter_upwards [e] with t ht
  rw [smul_eq_mul,mul_right_comm,ht,mul_assoc]

theorem append_one {p : ι → X} (h : LinearIndependent ℂ p)
    {U : Submodule ℂ X} (m : ∀ i, p i ∈ U) {x : X} (n : x ∉ U) :
    LinearIndependent ℂ (Sum.elim p (fun _ : Unit => x)) := by
  have nz : U.mkQ x ≠ 0 := fun e => n ((Submodule.Quotient.mk_eq_zero _).mp e)
  apply joined_independent (D := U.mkQ) h
    (fun i => (Submodule.Quotient.mk_eq_zero _).mpr (m i))
  rw [Fintype.linearIndependent_iff]
  intro f e i
  cases i
  rw [Fintype.sum_unique] at e
  exact (smul_eq_zero.mp e).resolve_right nz

theorem append_det [DecidableEq ι] (z : Basis (ι ⊕ Unit) ℂ Y)
    (u : ι → Y) (v : Y) (c : ℂ) :
    z.det (Sum.elim u (fun _ : Unit => c • v)) =
      c * z.det (Sum.elim u (fun _ : Unit => v)) := by
  let a : ι ⊕ Unit → ℂ := Sum.elim (fun _ => 1) (fun _ => c)
  let b := Sum.elim u (fun _ : Unit => v)
  have e : Sum.elim u (fun _ : Unit => c • v) = fun i => a i • b i := by
    funext i
    cases i <;> simp [a,b]
  rw [e,z.det.map_smul_univ,Fintype.prod_sum_type]
  simp [a,b]

theorem CoversAt.loss [FiniteDimensional ℂ Y] {j : ℕ} (z : Basis (Fin j ⊕ Unit) ℂ Y) {D : ℂ → X →ₗ[ℂ] Y}
    {E : X →ₗ[ℂ] Y} {d : ℕ} (r : ∀ x, Runs (fun t => D t x) d (E x))
    {a : ℂ} (rank : rk (D a) = j) {x : X} {v : Y} (n : v ∉ LinearMap.range (D a))
    {g f : ℂ → ℂ} (e : ∀ t, D t x = f t • v) (s : DivAt g f a) :
    CoversAt z D g a := by
  let U := LinearMap.range (D a)
  let b := finBasisOfFinrankEq ℂ U rank
  choose w h using fun i => (b i).property
  have hi : LinearIndependent ℂ (D a ∘ w) := by
    rw [show D a ∘ w = U.subtype ∘ b from funext h]
    exact b.linearIndependent.map' _ (Submodule.ker_subtype _)
  let l : Fin j ⊕ Unit → X := Sum.elim w (fun _ => x)
  let T (t : ℂ) := Sum.elim (D t ∘ w) (fun _ : Unit => v)
  have c : Curve (fun t => z.det (T t)) :=
    (appended z (p := fun t => D t ∘ w) (v := E ∘ w) (d := fun _ => d)
      (fun i => r (w i)) (fun _ => v)).curve
  have q : z.det (T a) ≠ 0 :=
    volume_ne z (append_one (U := U) hi (fun i => ⟨w i,rfl⟩) n)
  obtain ⟨r,s,u,h,nr,k⟩ := s
  refine ⟨l,_,s,u.smul c,h,mul_ne_zero nr q,?_⟩
  filter_upwards [k] with t ht
  have eq : D t ∘ l = Sum.elim (D t ∘ w) (fun _ : Unit => f t • v) := by
    funext i
    cases i <;> simp [l,e]
  rw [eq,append_det,smul_eq_mul,← mul_assoc,ht]
  exact mul_right_comm _ _ _

end Rank41.Poles

#print axioms Rank41.Poles.CoversAt.loss


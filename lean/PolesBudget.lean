import PolesBasis

/-! # A degree bound from local completions of a matrix -/

noncomputable section
namespace Rank41.Poles
open Module Motion Extn Filter


variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def CoversAt (z : Basis κ ℂ Y) (D : ℂ → X →ₗ[ℂ] Y) (g : ℂ → ℂ) (a : ℂ) :=
  ∃ (w : κ → X) (r s : ℂ → ℂ), Curve r ∧ Curve s ∧ r a ≠ 0 ∧
    ∀ᶠ t in cofinite, g t * r t = z.det (D t ∘ w) * s t

theorem det_action (z : Basis κ ℂ Y) {D : ℂ → X →ₗ[ℂ] Y}
    {E : X →ₗ[ℂ] Y} {d : ℕ} (r : ∀ x, Runs (fun t => D t x) d (E x)) (w : κ → X) :
    Runs (fun t => z.det (D t ∘ w)) (Fintype.card κ * d) (z.det (E ∘ w)) := by
  simpa using run_basis z (u := fun t => D t ∘ w) (v := E ∘ w)
    (d := fun _ => d) (fun i => r (w i))

theorem CoversAt.full (z : Basis κ ℂ Y) {D : ℂ → X →ₗ[ℂ] Y}
    {E : X →ₗ[ℂ] Y} {d : ℕ} (r : ∀ x, Runs (fun t => D t x) d (E x))
    {g : ℂ → ℂ} (h : Curve g) {a : ℂ} (s : Function.Surjective (D a)) :
    CoversAt z D g a := by
  choose w e using fun i => s (z i)
  refine ⟨w,_,g,(det_action z r w).curve,h,?_,Eventually.of_forall fun _ => mul_comm _ _⟩
  rw [show D a ∘ w = ⇑z from funext e,z.det_self]
  exact one_ne_zero

theorem pole_bound (b : Basis (ι ⊕ κ) ℂ X) (z : Basis κ ℂ Y)
    {D : ℂ → X →ₗ[ℂ] Y} {E : X →ₗ[ℂ] Y} {d : ℕ}
    (r : ∀ x, Runs (fun t => D t x) d (E x)) (full : Function.Surjective E)
    {g : ℂ → ℂ} {m : ℕ} {e : ℂ} (c : Runs g m e) (ne : ∃ x, g x ≠ 0)
    (cover : ∀ a, CoversAt z D g a)
    {p : ℂ → ι → X} {v : ι → X} {δ : ι → ℕ}
    (w : ∀ i, Runs (fun t => p t i) (δ i) (v i))
    (k : ∀ t i, D t (p t i) = 0)
    (a : ∃ t, LinearIndependent ℂ (p t)) :
    Fintype.card κ * d ≤ m + ∑ i, δ i := by
  choose u eu using fun i => full (z i)
  let num := fun t => g t * b.det (Sum.elim (p t) u)
  let den := fun t => z.det (D t ∘ u)
  have hn := c.smul (appended b w u)
  have hd := det_action z r u
  have ld : z.det (E ∘ u) ≠ 0 := by
    rw [show E ∘ u = ⇑z from funext eu,z.det_self]
    exact one_ne_zero
  obtain ⟨a,ha⟩ := a
  have ind := regular_independence w ha
  obtain ⟨x,nx⟩ := ne
  have nn : ∃ t, num t ≠ 0 := by
    obtain ⟨t,hp,g₁,g₂⟩ := (ind.and ((c.curve.generic_ne (a := x) nx).and
      (nonzero_generic hd ld))).exists
    exact ⟨t,mul_ne_zero g₁ (volume_ne b (joined_independent hp (k t) (volume_inj z g₂)))⟩
  have reg : Regular num den := by
    intro t
    obtain ⟨l,r₀,s,hr,hs,nr,id⟩ := cover t
    refine ⟨r₀,_,hr,(appended b w l).curve.smul hs,nr,?_⟩
    filter_upwards [ind,id] with x hi hu
    obtain ⟨q,hq⟩ := complementary b z hi (D x) (k x)
    unfold num den
    rw [← hq u,smul_eq_mul]
    rw [← hq l] at hu
    calc
      _ = (g x * r₀ x) * b.det (Sum.elim (p x) u) := by ring
      _ = _ := by rw [hu]; ring
  exact reg.degree hn hd nn ld

end Rank41.Poles

#print axioms Rank41.Poles.CoversAt.full
#print axioms Rank41.Poles.pole_bound


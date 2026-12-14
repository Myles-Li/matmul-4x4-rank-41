import CauProduct

/-! # A three-dimensional span from two overlapping planes

When multiplication by the common diagonal sends a plane to a second
plane and their sum has dimension three, the sum lies on a quadratic
chain. This gives the mixed-product bound without any choice of
coordinates on the two planes.
-/

noncomputable section
namespace Rank41.Cauchy
open Module Filter

variable {A X : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup X] [Module ℂ X]
    {t : A} {U V H : Submodule ℂ A} {f g : X →ₗ[ℂ] A}

theorem overlap (inj : Function.Injective f) (diag : ∀ x, g x = t * f x)
    (sep : ∀ h : ℂ, ∀ x, g x = h • f x → x = 0)
    (size : finrank ℂ ↥(LinearMap.range f ⊔ LinearMap.range g) ≤ finrank ℂ X + 1) :
    ∃ a, LinearMap.range f ⊔ LinearMap.range g ≤ chain t a (finrank ℂ X) := by
  have p : Free (LinearMap.mulLeft ℂ t) (LinearMap.range f) := by
    rintro h _ ⟨x,rfl⟩ e
    have q : x = 0 := sep h x ((diag x).trans e)
    rw [q,map_zero]
  have m : (LinearMap.range f).map (LinearMap.mulLeft ℂ t) ≤ LinearMap.range g := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,diag x⟩
  rw [← LinearMap.finrank_range_of_inj inj] at size ⊢
  exact chain_cover p le_sup_left (m.trans le_sup_right) size

theorem conic (p : Free (LinearMap.mulLeft ℂ t) V)
    (s : ∀ᶠ h : ℂ in cofinite,
      finrank ℂ ↥(U ⊔ V.map (LinearMap.mulLeft ℂ t - h • LinearMap.id)) ≤ finrank ℂ V + 1)
    (v : finrank ℂ V ≤ 8)
    (inj : Function.Injective f) (diag : ∀ x, g x = t * f x)
    (sep : ∀ h : ℂ, ∀ x, g x = h • f x → x = 0)
    (two : finrank ℂ X = 2) (three : finrank ℂ ↥(LinearMap.range f ⊔ LinearMap.range g) ≤ 3)
    (l : H ≤ LinearMap.range f ⊔ LinearMap.range g) :
    finrank ℂ ↥(H * U) ≤ 11 := by
  obtain ⟨_,a⟩ := overlap inj diag sep (by omega)
  obtain ⟨_,b⟩ := cover_all p s
  exact (product_size (l.trans a) b).trans (by omega)

end Rank41.Cauchy

#print axioms Rank41.Cauchy.overlap
#print axioms Rank41.Cauchy.conic

import RowCapacity

/-! # Dimension estimates for linear families with vanishing conditions -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

variable {A B C D : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]

abbrev rk {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (L : A →ₗ[ℂ] B) := finrank ℂ (LinearMap.range L)

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ C] in
theorem rk_mono {a : A →ₗ[ℂ] B} {b : A →ₗ[ℂ] C}
    (h : ∀ x, a x = 0 → b x = 0) : rk b ≤ rk a := by
  have s : LinearMap.ker a ≤ LinearMap.ker b := fun x hx => h x hx
  have t := Submodule.finrank_mono s
  have m := a.finrank_range_add_finrank_ker
  have n := b.finrank_range_add_finrank_ker
  unfold rk
  omega

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ C] in
theorem rk_prod (a : A →ₗ[ℂ] B) (b : A →ₗ[ℂ] C) : rk (a.prod b) ≤ rk a + rk b := by
  let e := a.rangeRestrict.prod b.rangeRestrict
  have le : rk (a.prod b) ≤ rk e := by
    apply rk_mono
    intro x eq
    exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst eq))
      (congrArg Subtype.val (congrArg Prod.snd eq))
  have u := Submodule.finrank_le (LinearMap.range e)
  rw [finrank_prod] at u
  exact le.trans u

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ C] in
theorem rk_restrict (a : A →ₗ[ℂ] B) (b : A →ₗ[ℂ] C) :
    rk b ≤ rk a + rk (b.domRestrict (LinearMap.ker a)) := by
  let d := b.domRestrict (LinearMap.ker a)
  let l := ((LinearMap.ker a).subtype.comp (LinearMap.ker d).subtype).codRestrict
    (LinearMap.ker b) (fun x => x.property)
  have inj : Function.Injective l :=
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : LinearMap.ker b => x.val) e))
  have q := LinearMap.finrank_le_finrank_of_injective inj
  have x := a.finrank_range_add_finrank_ker
  have y := b.finrank_range_add_finrank_ker
  have z := d.finrank_range_add_finrank_ker
  change finrank ℂ (LinearMap.range b) ≤ finrank ℂ (LinearMap.range a) +
    finrank ℂ (LinearMap.range d)
  omega

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C] in
def descend (d : A →ₗ[ℂ] B →ₗ[ℂ] C) (S : Submodule ℂ B)
    (h : ∀ x, S ≤ LinearMap.ker (d x)) : A →ₗ[ℂ] (B ⧸ S) →ₗ[ℂ] C where
  toFun x := S.liftQ (d x) (h x)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    obtain ⟨w,rfl⟩ := S.mkQ_surjective z
    exact LinearMap.congr_fun (d.map_add x y) w
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    obtain ⟨w,rfl⟩ := S.mkQ_surjective z
    exact LinearMap.congr_fun (d.map_smul c x) w

theorem rk_vanish (d : A →ₗ[ℂ] B →ₗ[ℂ] C) (S : Submodule ℂ B)
    (h : ∀ x, S ≤ LinearMap.ker (d x)) :
    rk d ≤ (finrank ℂ B - finrank ℂ S) * finrank ℂ C := by
  have h' : rk d ≤ rk (descend d S h) := by
    apply rk_mono
    intro x hx
    ext w
    exact LinearMap.congr_fun hx (S.mkQ w)
  have ub := Submodule.finrank_le (LinearMap.range (descend d S h))
  rw [finrank_linearMap] at ub
  have eq := S.finrank_quotient_add_finrank
  rw [show finrank ℂ B - finrank ℂ S = finrank ℂ (B ⧸ S) by omega]
  exact h'.trans ub

end Rank41

#print axioms Rank41.rk_vanish
#print axioms Rank41.rk_restrict

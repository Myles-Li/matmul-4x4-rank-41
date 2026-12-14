import ExchangeRank
import ColumnMaps

/-! # Exchange over a three-space with a prescribed kernel line -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

variable {A T B : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]

def contain (d : A →ₗ[ℂ] B →ₗ[ℂ] T) (S : Submodule ℂ T)
    (h : ∀ x v, d x v ∈ S) : A →ₗ[ℂ] B →ₗ[ℂ] S where
  toFun x := (d x).codRestrict S (h x)
  map_add' x y := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (LinearMap.congr_fun (d.map_add x y) v)
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (LinearMap.congr_fun (d.map_smul c x) v)

omit [FiniteDimensional ℂ T] [FiniteDimensional ℂ B] in
theorem contain_rank (d : A →ₗ[ℂ] B →ₗ[ℂ] T) (S : Submodule ℂ T)
    (h : ∀ x v, d x v ∈ S) : rk d ≤ rk (contain d S h) := by
  apply rk_mono
  intro x hx
  apply LinearMap.ext
  intro v
  exact congrArg Subtype.val (LinearMap.congr_fun hx v)

theorem rk_contained (d : A →ₗ[ℂ] B →ₗ[ℂ] T) (S : Submodule ℂ T)
    (h : ∀ x v, d x v ∈ S) : rk d ≤ finrank ℂ B * finrank ℂ S := by
  have v := Submodule.finrank_le (LinearMap.range (contain d S h))
  rw [finrank_linearMap] at v
  exact (contain_rank d S h).trans v

theorem exchange_three (d : A →ₗ[ℂ] T →ₗ[ℂ] V) (g : A →ₗ[ℂ] V →ₗ[ℂ] T)
    (t : finrank ℂ T = 3) {z : T} (nz : z ≠ 0) (kills : ∀ x, d x z = 0)
    (e : Exchange.Symm d g) (big : 3 ≤ rk d)
    (sep : 5 ≤ rk d ∨ ∀ w, (∀ x, d x w = 0) → w ∈ Submodule.span ℂ {z}) :
    rk g ≤ 5 ∧ (6 ≤ rk d → rk g ≤ 4) := by
  let S := Submodule.span ℂ {z}
  have one : finrank ℂ S = 1 := finrank_span_singleton nz
  have two : finrank ℂ (T ⧸ S) = 2 := by
    have u := S.finrank_quotient_add_finrank
    omega
  have kl : ∀ x, S ≤ LinearMap.ker (d x) :=
    fun x => Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (kills x))
  let D := descend d S kl
  let H : A →ₗ[ℂ] V →ₗ[ℂ] (T ⧸ S) := (S.mkQ.compRight ℂ).comp g
  have big' : rk d ≤ rk D := by
    apply rk_mono
    intro x hx
    apply LinearMap.ext
    intro w
    exact LinearMap.congr_fun hx (S.mkQ w)
  have sym : Exchange.Symm D H := e
  have kills_line (w : T ⧸ S) (h : ∀ x, D x w = 0) : w = 0 := by
    rcases sep with high | p
    · exact Exchange.separates D two (high.trans big') h
    obtain ⟨v,rfl⟩ := S.mkQ_surjective w
    exact (Submodule.Quotient.mk_eq_zero _).mpr (p v h)
  have est := Exchange.bound D H two sym (big.trans big') kills_line
  have key := rk_restrict H g
  have bound : ∀ x : LinearMap.ker H, ∀ v, g.domRestrict (LinearMap.ker H) x v ∈ S := by
    intro x v
    exact (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.congr_fun
      (show H x.val = 0 from x.property) v)
  have b := rk_contained _ S bound
  rw [one,show finrank ℂ V = 4 by simp [V,V4]] at b
  omega

theorem exchange_control (m g : A →ₗ[ℂ] M4 ℂ) {y : V} (ny : y ≠ 0)
    {z : perp y} (nz : z ≠ 0) (kills : ∀ x, m x *ᵥ z.val = 0)
    (im : ∀ x, vecMul y (g x) = 0) (e : ∀ x u, m x * g u = m u * g x)
    (big : 3 ≤ rk ((restrictY y).comp m))
    (sep : 5 ≤ rk ((restrictY y).comp m) ∨ ∀ w : perp y,
      (∀ x, m x *ᵥ w.val = 0) → w ∈ Submodule.span ℂ {z}) :
    rk g ≤ 5 ∧ (6 ≤ rk ((restrictY y).comp m) → rk g ≤ 4) := by
  let d := (restrictY y).comp m
  have hit : ∀ x v, applyMat.comp g x v ∈ perp y := fun x v => hitsY (im x) v
  let G := contain (applyMat.comp g) _ hit
  have ex : Exchange.Symm d G := by
    intro x u v
    change m x *ᵥ (g u *ᵥ v) = m u *ᵥ (g x *ᵥ v)
    rw [mulVec_mulVec,mulVec_mulVec,e]
  have a' : rk g ≤ rk (applyMat.comp g) := by
    apply rk_mono
    intro x hx
    exact applyMat_inj (hx.trans (map_zero applyMat).symm)
  have a := a'.trans (contain_rank (applyMat.comp g) _ hit)
  have b := exchange_three (T := ↥(perp y)) d G (perp_dim ny) nz kills ex big sep
  exact ⟨a.trans b.1,fun z => a.trans (b.2 z)⟩


theorem exchange_matrices (m g : A →ₗ[ℂ] M4 ℂ) {y : V} (ny : y ≠ 0)
    {z : perp y} (nz : z ≠ 0) (kills : ∀ x, m x *ᵥ z.val = 0)
    (im : ∀ x, vecMul y (g x) = 0) (e : ∀ x u, m x * g u = m u * g x)
    (big : 5 ≤ rk ((restrictY y).comp m)) :
    rk g ≤ 5 ∧ (6 ≤ rk ((restrictY y).comp m) → rk g ≤ 4) :=
  exchange_control m g ny nz kills im e (by omega) (Or.inl big)

end Rank41

#print axioms Rank41.exchange_matrices

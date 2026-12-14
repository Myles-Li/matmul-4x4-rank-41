import TrioRows

/-! # A count for a supported family paired with a restricted second input -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}


variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

abbrev projection (I : Finset (Fin 40)) (B : X →ₗ[ℂ] Words 40) := rk ((coordinateMap I).comp B)

theorem sub_rank {Y : Type} [AddCommGroup Y] [Module ℂ Y] (f : X →ₗ[ℂ] Y)
    (T : Submodule ℂ X) {k : ℕ} (d : finrank ℂ X ≤ finrank ℂ T + k) :
    rk f ≤ rk (f.domRestrict T) + k := by
  have r := Twv.balance T f
  rw [← LinearMap.range_domRestrict] at r
  have s := f.finrank_range_add_finrank_ker
  have t := Submodule.finrank_mono (inf_le_right : T ⊓ LinearMap.ker f ≤ LinearMap.ker f)
  unfold rk
  omega

theorem cost_orth {D : Code} {I : Finset (Fin 40)} (l : Located D I)
    (B : X →ₗ[ℂ] Words 40) (T : Submodule ℂ X) {k : ℕ} (d : finrank ℂ X ≤ finrank ℂ T + k)
    (p : ∀ w ∈ D, ∀ x ∈ T, w ⬝ᵥ B x = 0) :
    finrank ℂ D + projection I B ≤ I.card + k := by
  let g := (coordinateMap I).comp B
  let L := (dotProductBilin ℂ ℂ).comp ((coordinateMap I).domRestrict D)
  have j : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    apply Subtype.ext
    funext i
    by_cases h : i ∈ I
    · have u : coordinateMap I x.val ⬝ᵥ Pi.single (⟨i,h⟩ : ↥I) 1 = 0 :=
        LinearMap.congr_fun e _
      rwa [dotProduct_single,mul_one] at u
    exact l _ x.property _ h
  let R := LinearMap.range (g.domRestrict T)
  have z (x : D) : R ≤ LinearMap.ker (L x) := by
    rintro _ ⟨y,rfl⟩
    change ∑ i : ↥I, x.val i.val * B y.val i.val = 0
    let f := fun i => x.val i * B y.val i
    have sub : ∀ i, f i ≠ 0 → i ∈ I := fun i n =>
      by_contra fun m => n (by unfold f;rw [l _ x.property _ m,zero_mul])
    exact ((Finset.sum_subtype I (fun _ => Iff.rfl) f).symm.trans
      (Fintype.sum_subset sub)).trans (p _ x.property _ y.property)
  have h := rk_vanish L R z
  rw [rk,LinearMap.finrank_range_of_inj j,finrank_pi,Fintype.card_coe,finrank_self,mul_one] at h
  have u : finrank ℂ R ≤ I.card := R.finrank_le.trans_eq (by simp)
  have b : projection I B ≤ finrank ℂ R + k := sub_rank g T d
  have aux (v r w t z : ℕ) (x : v ≤ t - r) (y : r ≤ t) (q : w ≤ r+z) :
      v+w ≤ t+z := by omega
  exact aux _ _ _ _ _ h u b

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.sub_rank
#print axioms Rank41.Radial.Quint.cost_orth

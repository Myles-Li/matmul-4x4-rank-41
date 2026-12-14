import TwvReadback

/-! # A general two-row exclusion criterion -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


abbrev dropped (r : Radial n) (ρ : Mat4 →ₗ[ℂ] PlaneRows) :=
  (firstSlot r ⊓ LinearMap.ker ρ : Submodule ℂ Mat4)

theorem dropped_count (r : Radial n) (ρ : Mat4 →ₗ[ℂ] PlaneRows) :
    finrank ℂ ((firstSlot r).map ρ) + finrank ℂ (dropped r ρ) = 14 := by
  have e : (firstSlot r).map ρ = LinearMap.range (ρ.domRestrict (firstSlot r)) := by
    ext x
    constructor
    · rintro ⟨M,hM,rfl⟩; exact ⟨⟨M,hM⟩,rfl⟩
    · rintro ⟨M,rfl⟩; exact ⟨M.val,M.property,rfl⟩
  rw [e,← first_dim r]
  exact restrict_count _ _

theorem dominates {W : Submodule ℂ Mat4} {C D : Mat4}
    (h : ∃ a d : ℂ, ∀ M ∈ W, M * (a • C + d • D) = 0 → M = 0) :
    finrank ℂ W ≤ finrank ℂ (panel W C D) := by
  obtain ⟨a,d,k⟩ := h
  let f := (post (a • C + d • D)).domRestrict W
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M e
    exact Subtype.ext (k _ M.property e)
  have le : LinearMap.range f ≤ panel W C D := by
    rintro _ ⟨M,rfl⟩
    change M.val * (a • C + d • D) ∈ _
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (west _ _ M.property))
      (Submodule.smul_mem _ _ (east _ _ M.property))
  simpa only [LinearMap.finrank_range_of_inj inj] using Submodule.finrank_mono le

theorem score {C D : Mat4} {ρ : Mat4 →ₗ[ℂ] PlaneRows} {u : V → Words n}
    (cov : r.Covered) (e : Eligible (entries r.A) (entries r.N))
    (h : ∀ M ∈ firstSlot r, ∀ N ∈ firstSlot r, ∀ v, raw r.F N (diag r.F M (u v)) =
      outerTwo (M *ᵥ C *ᵥ v) (M *ᵥ D *ᵥ v) (ρ N) +
        outerTwo (N *ᵥ C *ᵥ v) (N *ᵥ D *ᵥ v) (ρ M))
    (strong : StrongPencil C D) (sep : ∀ v : V, C *ᵥ v = 0 → D *ᵥ v = 0 → v = 0)
    (small : finrank ℂ (dropped r ρ) ≤ 8)
    (det : ∃ a d : ℂ, ∀ M ∈ dropped r ρ, M * (a • C + d • D) = 0 → M = 0) :
    40 + r.I.card ≤ n := by
  let f := samples r.F u
  let g := f.domRestrict (supportedOff r.I)
  have p : Packed (firstSlot r) C D ρ (LinearMap.range g) := by
    intro M hm N hn
    exact ⟨⟨_,productRead_mem cov M hn⟩,sample_product _ _ (h M hm N hn)⟩
  have k := lower_product cov (W := dropped r ρ) inf_le_left f (by
    intro M hm N hn
    apply sample_zero
    intro v
    rw [h _ hm.1 _ hn.1,show ρ N = 0 from hn.2,show ρ M = 0 from hm.2]
    simp [outerTwo])
  have b := forty p strong inf_le_left inf_le_right (dropped_count r ρ) small
    (dominates det) (panel_lower e strong sep)
  have a := LinearMap.finrank_range_add_finrank_ker (K := ℂ)
    (V := ↥(supportedOff r.I)) (V₂ := ArraySpace) g
  change finrank ℂ (dropped r ρ) ≤ finrank ℂ (LinearMap.ker g) at k
  have low : 40 ≤ finrank ℂ (supportedOff r.I) :=
    b.trans ((Nat.add_le_add le_rfl k).trans_eq a)
  have q := dim_off r.I
  rw [Fintype.card_fin] at q
  omega

end Rank41.Twv

#print axioms Rank41.Twv.dropped_count
#print axioms Rank41.Twv.dominates
#print axioms Rank41.Twv.score

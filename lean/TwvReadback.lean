import TwvPairSquare
import TwvSquareWords

/-! # Recovering array entries without choosing linear word representatives -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


variable (F : Square ℂ (Fin n)) (u : V → Words n)

def view (s : Words n) : ArraySpace where
  toFun x := Matrix.of fun i j =>
    (out F (filterWord s (u (Pi.single j 1))) *ᵥ x) i
  map_add' x y := by ext i j; simp [mulVec_add]
  map_smul' c x := by ext i j; simp [mulVec_smul]

def samples : Words n →ₗ[ℂ] ArraySpace where
  toFun := view F u
  map_add' s t := by
    have h (w : Words n) : filterWord (s+t) w = filterWord s w + filterWord t w := by
      funext k; simp [filter_eq,add_mul]
    apply LinearMap.ext
    intro x
    ext i j
    simp [view,h,map_add,add_mulVec]
  map_smul' c s := by
    have h (w : Words n) : filterWord (c • s) w = c • filterWord s w := by
      funext k; simp [filter_eq,mul_assoc]
    apply LinearMap.ext
    intro x
    ext i j
    simp [view,h,map_smul,smul_mulVec]

theorem sample_eq (s : Words n) (x : V) (i j : Fin 4) :
    samples F u s x i j = (out F (filterWord s (u (Pi.single j 1))) *ᵥ x) i := rfl

theorem sample_product {C D M N : Mat4} {ρ : Mat4 →ₗ[ℂ] PlaneRows}
    (h : ∀ v, raw F N (diag F M (u v)) =
      outerTwo (M *ᵥ C *ᵥ v) (M *ᵥ D *ᵥ v) (ρ N) +
        outerTwo (N *ᵥ C *ᵥ v) (N *ᵥ D *ᵥ v) (ρ M)) :
    samples F u (productRead F N M) = tile C D M (ρ N) + tile C D N (ρ M) := by
  apply LinearMap.ext
  intro x
  ext i j
  rw [sample_eq,product_filter,h,add_mulVec,← tile_outer,← tile_outer]
  simp

theorem sample_zero {M N : Mat4}
    (h : ∀ v, raw F N (diag F M (u v)) = 0) :
    samples F u (productRead F N M) = 0 := by
  apply LinearMap.ext
  intro x
  ext i j
  rw [sample_eq,product_filter,h,zero_mulVec]
  rfl

end Rank41.Twv

#print axioms Rank41.Twv.sample_product
#print axioms Rank41.Twv.sample_zero

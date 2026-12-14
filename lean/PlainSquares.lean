import PlainLimit

/-! # The span of active products and its kernel contribution -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

namespace Pencil2

variable {r : Radial 40}

def squares (r : Radial 40) : Submodule ℂ (Words 40) :=
  Submodule.span ℂ {w | ∃ M ∈ firstSlot r, ∃ N ∈ firstSlot r, productRead r.F N M = w}

theorem square_mem {M N : Mat4} (a : M ∈ firstSlot r) (b : N ∈ firstSlot r) :
    productRead r.F N M ∈ squares r := Submodule.subset_span ⟨M,a,N,b,rfl⟩

theorem squares_le (c : r.Covered) : squares r ≤ supportedOff r.I := by
  apply Submodule.span_le.mpr
  rintro _ ⟨M,_,N,n,rfl⟩
  exact productRead_mem c M n

theorem square_price {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (W : Submodule ℂ Mat4) (le : W ≤ firstSlot r)
    (f : Words 40 →ₗ[ℂ] Z)
    (z : ∀ M ∈ W, ∀ N ∈ W, f (productRead r.F N M) = 0) :
    finrank ℂ ((squares r).map f) + finrank ℂ W ≤ finrank ℂ (squares r) := by
  obtain ⟨N,h⟩ := max_coordinate ((labels r.F).domRestrict W)
  let a := (productRead r.F N.val).domRestrict W
  have l : LinearMap.range a ≤ squares r ⊓ LinearMap.ker f := by
    rintro _ ⟨M,rfl⟩
    exact ⟨square_mem (le M.property) (le N.property),z _ M.property _ N.property⟩
  have i : Function.Injective a := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M e
    apply Subtype.ext
    apply label_inj r
    funext k
    have t : labels r.F N.val k * labels r.F M.val k = 0 := congrFun e k
    exact (mul_eq_zero.mp t).elim (fun d => h _ d M) id
  have k := Submodule.finrank_mono l
  rw [LinearMap.finrank_range_of_inj i] at k
  exact (Nat.add_le_add_left k _).trans_eq (balance _ _)

open Coordinates

variable {E U : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]

def readings (C : E →ₗ[ℂ] U →ₗ[ℂ] V) : firstSlot r →ₗ[ℂ] E →ₗ[ℂ] Scores U where
  toFun M := measured C M.val
  map_add' M N := by
    apply LinearMap.ext
    intro e
    apply LinearMap.ext
    intro x
    change measured C (M.val + N.val) e x = measured C M.val e x + measured C N.val e x
    simp only [measured_at,add_mulVec,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' a M := by
    apply LinearMap.ext
    intro e
    apply LinearMap.ext
    intro x
    change measured C (a • M.val) e x = a • measured C M.val e x
    simp only [measured_at,smul_mulVec,Pi.smul_apply,Finset.smul_sum]

theorem read_zero (C : E →ₗ[ℂ] U →ₗ[ℂ] V) {M : Mat4} {e : E}
    (z : measured C M e = 0) (T : U) : M *ᵥ C e T = 0 := by
  funext i
  have k := LinearMap.congr_fun z (Pi.single i T)
  rw [measured_at,Finset.sum_eq_single i] at k
  · rwa [Pi.single_eq_same] at k
  · intro j _ n
    simp [Pi.single_eq_of_ne n]
  · simp

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.square_price
#print axioms Rank41.Twv.Pencil2.read_zero

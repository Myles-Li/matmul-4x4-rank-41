import TwvSplit

/-! # Raw squares and the independent kernel contribution -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


def labels (F : Square ℂ (Fin n)) : Mat4 →ₗ[ℂ] Words n := LinearMap.pi F.left

def productRead (F : Square ℂ (Fin n)) (N : Mat4) : Mat4 →ₗ[ℂ] Words n :=
  (diag F N).comp (labels F)

theorem productRead_eq (F : Square ℂ (Fin n)) (M N : Mat4) (k : Fin n) :
    productRead F N M k = F.left k N * F.left k M := rfl

theorem productRead_mem (g : r.Covered) (M : Mat4) {N : Mat4} (h : N ∈ firstSlot r) :
    productRead r.F N M ∈ supportedOff r.I := by
  apply (off_iff _ _).mpr
  intro i hi
  rw [productRead_eq,g _ (first_iff.mp h).1 (first_iff.mp h).2 _ (r.silent _ hi),zero_mul]

theorem product_filter (F : Square ℂ (Fin n)) (M N : Mat4) (w : Words n) :
    out F (filterWord (productRead F N M) w) = raw F N (diag F M w) := by
  change _ = out F (diag F N (diag F M w))
  congr 1
  exact funext fun i => mul_assoc _ _ _

theorem label_inj (r : Radial n) {M : Mat4} (e : labels r.F M = 0) : M = 0 := by
  have z : send r.F M 1 = 0 := by
    funext k
    rw [send_apply,show r.F.left k M = 0 from congrFun e k,zero_mul]
    rfl
  have h := recover r.F r.correct M 1
  rw [z,map_zero,Matrix.mul_one] at h
  exact h.symm

theorem lower_product {X : Type} [AddCommGroup X] [Module ℂ X] (g : r.Covered)
    {W : Submodule ℂ Mat4} (le : W ≤ firstSlot r)
    (f : Words n →ₗ[ℂ] X)
    (z : ∀ M ∈ W, ∀ N ∈ W, f (productRead r.F N M) = 0) :
    finrank ℂ W ≤ finrank ℂ (LinearMap.ker (f.domRestrict (supportedOff r.I))) := by
  obtain ⟨N,h⟩ := max_coordinate ((labels r.F).domRestrict W)
  let a := ((productRead r.F N.val).domRestrict W).codRestrict (supportedOff r.I)
    (fun M => productRead_mem g M.val (le N.property))
  have s : LinearMap.range a ≤ LinearMap.ker (f.domRestrict (supportedOff r.I)) := by
    rintro _ ⟨M,rfl⟩
    exact z _ M.property _ N.property
  have i : Function.Injective a := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M e
    apply Subtype.ext
    apply label_inj r
    funext k
    have l : labels r.F N.val k * labels r.F M.val k = 0 :=
      congrArg (fun w : supportedOff r.I => w.val k) e
    exact (mul_eq_zero.mp l).elim (fun d => h _ d M) id
  simpa only [LinearMap.finrank_range_of_inj i] using Submodule.finrank_mono s

end Rank41.Twv

#print axioms Rank41.Twv.product_filter
#print axioms Rank41.Twv.lower_product

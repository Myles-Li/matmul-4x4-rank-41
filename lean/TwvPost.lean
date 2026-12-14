import TwvColumn

/-! # At most four degrees of freedom are lost by a column -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial



open Pencil

theorem post_kernel {K : Mat4} (high : 3 ≤ K.rank) : finrank ℂ (LinearMap.ker (post K)) ≤ 4 := by
  let W := LinearMap.ker (post K)
  let f := applyMat.domRestrict W
  have van (M : W) : cols K ≤ LinearMap.ker (f M) := by
    rintro _ ⟨v,rfl⟩
    change M.val *ᵥ K *ᵥ v = 0
    rw [mulVec_mulVec,show M.val * K = 0 from M.property,zero_mulVec]
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (applyMat_inj e)
  have u := rk_vanish f _ van
  unfold rk at u
  rw [LinearMap.finrank_range_of_inj inj,dimCols,dimV] at u
  exact u.trans (by omega)

theorem post_lower (L : Submodule ℂ Mat4) {K : Mat4} (high : 3 ≤ K.rank) :
    finrank ℂ L ≤ finrank ℂ (L.map (post K)) + 4 := by
  let f := (post K).domRestrict L
  have le : LinearMap.range f ≤ L.map (post K) := by
    rintro _ ⟨M,rfl⟩
    exact ⟨_,M.property,rfl⟩
  have k : (LinearMap.ker f).map L.subtype ≤ LinearMap.ker (post K) := by
    rintro _ ⟨M,h,rfl⟩
    exact h
  have d := (Submodule.finrank_mono k).trans (post_kernel high)
  rw [Submodule.finrank_map_subtype_eq] at d
  exact (f.finrank_range_add_finrank_ker.symm.le).trans
    (Nat.add_le_add (Submodule.finrank_mono le) d)

end Rank41.Twv

#print axioms Rank41.Twv.post_lower

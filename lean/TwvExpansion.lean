import TwvTooMany
import TwvWindowSize

/-! # The square count with a variable number of contractions -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


variable {E Z : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]


theorem expansion_conflict (cov : r.Covered) (two : r.I.card = 2)
    {F : Mat4 → E →ₗ[ℂ] Z} (hi : Expands r F)
    (R : Mat4 →ₗ[ℂ] V →ₗ[ℂ] E) (small : finrank ℂ E ≤ 3)
    (n : finrank ℂ (firstSlot r ⊓ LinearMap.ker R : Submodule ℂ Mat4) ≤ 9)
    (dec : Words 40 →ₗ[ℂ] V →ₗ[ℂ] Z)
    (h : ∀ M ∈ firstSlot r, ∀ N ∈ firstSlot r, ∀ v,
      dec (productRead r.F N M) v = F M (R N v) + F N (R M v)) : False := by
  obtain ⟨D,l,u⟩ := select_window R small n
  let a : Words 40 →ₗ[ℂ] D →ₗ[ℂ] Z :=
    { toFun := fun s => (dec s).domRestrict D
      map_add' := fun s t => by rw [map_add]; rfl
      map_smul' := fun c s => by rw [map_smul]; rfl }
  let S := LinearMap.range (a.domRestrict (supportedOff r.I))
  have mem (M) (m : M ∈ firstSlot r) (N) (p : N ∈ firstSlot r) :
      (F M).comp (visibleRows R D N) + (F N).comp (visibleRows R D M) ∈ S :=
    ⟨⟨_,productRead_mem cov M p⟩,LinearMap.ext (fun v => h M m N p v.val)⟩
  have j := lower_product cov (W := dark r R D) inf_le_left a (by
    intro M m N p
    apply LinearMap.ext
    intro v
    change dec (productRead r.F N M) v.val = 0
    rw [h _ m.1 _ p.1, ((dark_iff R).mp p).2 _ v.property,
      ((dark_iff R).mp m).2 _ v.property,map_zero,map_zero,add_zero])
  have k := (a.domRestrict (supportedOff r.I)).finrank_range_add_finrank_ker
  have d := dim_off r.I
  rw [two,Fintype.card_fin] at d
  have cost : finrank ℂ S + finrank ℂ (dark r R D) ≤ 38 :=
    (Nat.add_le_add_left j _).trans (k.le.trans ((show ∀ x : ℕ, 2+x = 40 → x≤38 by intros;omega) _ d))
  exact no_fit hi _ S mem cost l u

end Rank41.Twv

#print axioms Rank41.Twv.expansion_conflict

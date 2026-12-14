import TwvExpansion

/-! # A lower bound on the rank of an individual coordinate -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


variable {E U : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

namespace Coordinates
variable (C : E →ₗ[ℂ] U →ₗ[ℂ] V)

def Regular (C : E →ₗ[ℂ] U →ₗ[ℂ] V) :=
  ∀ u, u ≠ 0 → finrank ℂ (LinearMap.ker (C.flip u)) ≤ 1

theorem kernel_bound (d : finrank ℂ E = 3) (p : Regular C) {e : E} (n : e ≠ 0) :
    finrank ℂ (LinearMap.ker (C e)) ≤ 3 := by
  let H := Submodule.span ℂ {e}
  have l : finrank ℂ H = 1 := finrank_span_singleton n
  have find (S : Submodule ℂ E) (s : finrank ℂ S ≤ 2) : ∃ x, x ∉ S := by
    by_contra! bad
    have h : S = ⊤ := top_unique (fun x _ => bad x)
    rw [h,finrank_top,d] at s
    contradiction
  obtain ⟨x,nx⟩ := find H (by omega)
  obtain ⟨y,ny⟩ := find (H ⊔ Submodule.span ℂ {x}) (by
    apply (H.finrank_add_le_finrank_add_finrank _).trans
    rw [l,finrank_span_singleton (show x ≠ 0 from fun h => nx (by rw [h]; exact H.zero_mem))]
  )
  let K := LinearMap.ker (C e)
  have inj (u : K) (nu : u ≠ 0) (b : E) (z : C b u.val = 0) : b ∈ H := by
    have f : H ≤ LinearMap.ker (C.flip u.val) := Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (show C e u.val = 0 from u.property))
    have eq := Submodule.eq_of_le_of_finrank_le f
      ((p u.val (fun h => nu (Subtype.ext h))).trans l.ge)
    exact eq.ge (show C b u.val = 0 from z)
  by_contra! k
  rcases singular_member ((C x).domRestrict K) ((C y).domRestrict K)
    ((by decide : 0 < 3).trans k) (by rw [dimV]; exact k) with ⟨u,a,b⟩|⟨v,u,a,b⟩
  · exact nx (inj _ a x b)
  have m := inj u a (y - v • x) (by
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      show C y u.val = v • C x u.val from b,sub_self])
  exact ny (Submodule.mem_sup.mpr ⟨_,m,_,Submodule.mem_span_singleton.mpr ⟨v,rfl⟩,sub_add_cancel _ _⟩)

end Coordinates

end Rank41.Twv

#print axioms Rank41.Twv.Coordinates.kernel_bound

import TwvOrdered

/-! # Adding one evaluation direction at a time -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


variable {E : Type} [AddCommGroup E] [Module ℂ E]

def visibleRows (R : Mat4 →ₗ[ℂ] V →ₗ[ℂ] E) (D : Submodule ℂ V) :
    Mat4 →ₗ[ℂ] D →ₗ[ℂ] E where
  toFun M := (R M).domRestrict D
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

def dark (r : Radial 40) (R : Mat4 →ₗ[ℂ] V →ₗ[ℂ] E) (D : Submodule ℂ V) :=
  firstSlot r ⊓ LinearMap.ker (visibleRows R D)

theorem dark_iff (R : Mat4 →ₗ[ℂ] V →ₗ[ℂ] E) {M : Mat4} :
    M ∈ dark r R D ↔ M ∈ firstSlot r ∧ ∀ b ∈ D, R M b = 0 :=
  ⟨fun h => ⟨h.1,fun b m => LinearMap.congr_fun (LinearMap.mem_ker.mp h.2) ⟨b,m⟩⟩,
    fun h => ⟨h.1,LinearMap.mem_ker.mpr (LinearMap.ext fun b => h.2 _ b.property)⟩⟩

theorem dark_next (R : Mat4 →ₗ[ℂ] V →ₗ[ℂ] E) (D : Submodule ℂ V) (b : V) :
    dark r R (D ⊔ ray b) = dark r R D ⊓ LinearMap.ker ((LinearMap.applyₗ b).comp R) := by
  ext M
  rw [dark_iff,Submodule.mem_inf,dark_iff]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨⟨m,fun v hv => h _ (Submodule.mem_sup_left hv)⟩,
      show R M b = 0 from h b (Submodule.mem_sup_right (in_ray b))⟩
  rintro ⟨⟨m,h⟩,v⟩
  exact ⟨m,show D ⊔ ray b ≤ LinearMap.ker (R M) from sup_le
    (fun x hx => h x hx) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v))⟩

end Rank41.Twv

#print axioms Rank41.Twv.dark_next

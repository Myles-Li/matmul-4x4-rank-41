import HorizontalPanel

/-! # Two moving planes cover the muted coefficients -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

theorem Panel.fill {Z : Tensor 40} (u : Panel d Z) {R : Tensor 40} (p : ∀ a, R a ∈ LinearMap.range Z) :
    ∃ M : firstSlot r, ∀ a, R a = Z (vecMul a M.val) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  let _ := finite_part (LinearMap.range Z)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := firstSlot r)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥(LinearMap.range Z))
  let L : firstSlot r →ₗ[ℂ] V →ₗ[ℂ] LinearMap.range Z :=
    (LinearMap.compRight ℂ Z.rangeRestrict).comp
      ((applyMat.comp trMat).domRestrict (firstSlot r))
  have k : LinearMap.ker L = zeroRows r Z := by
    ext M
    rw [zeroRows_iff,LinearMap.mem_ker,LinearMap.ext_iff]
    apply forall_congr'
    intro a
    rw [← restrict_at]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have h := L.finrank_range_add_finrank_ker
  rw [k,Twv.first_dim] at h
  have e : LinearMap.range L = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
    (by rw [finrank_top,finrank_linearMap,dimV,u.width];have := u.enough;omega)
  obtain ⟨M,q⟩ := LinearMap.range_eq_top.mp e (R.codRestrict _ p)
  refine ⟨M,fun a => ?_⟩
  rw [← restrict_at]
  exact congrArg Subtype.val (LinearMap.congr_fun q.symm a)

theorem Chart.Jump.cover (g : d.Jump) :
    ∃ Z U, Panel d Z ∧ Panel d U ∧ muted t d.j ≤ LinearMap.range (Z.coprod U) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  obtain ⟨Z,h,_⟩ := g.panel (E := ⊥) (by rw [finrank_bot];decide)
  obtain ⟨U,k,n⟩ := g.panel ((scalar_rank h.scalar).ge.trans h.width.le)
  have l : LinearMap.range Z < LinearMap.range (Z.coprod U) := by
    rw [LinearMap.range_coprod]
    refine lt_of_le_not_ge le_sup_left ?_
    intro p
    apply n
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,e⟩ := (sup_le_iff.mp p).2 (show U a ∈ LinearMap.range U from ⟨_,rfl⟩)
    exact ⟨b,congrArg (signal 40 d.f) e⟩
  have j := Submodule.finrank_lt_finrank_of_lt l
  rw [h.width] at j
  refine ⟨Z,U,h,k,(Submodule.eq_of_le_of_finrank_le ?_ (g.dim.le.trans j)).ge⟩
  rw [LinearMap.range_coprod]
  exact sup_le (range_scalar h.scalar) (range_scalar k.scalar)

end Rank41.Ten

#print axioms Rank41.Ten.Panel.fill
#print axioms Rank41.Ten.Chart.Jump.cover

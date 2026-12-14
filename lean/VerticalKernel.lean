import VerticalDetector

/-! # A common scalar test for all residual maps -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

def atMatrix (M : Mat4) : r.pairSpace →ₗ[ℂ] V :=
  (readAt r.F M).comp t.base -
  (Seven.decodeAt r v.s).comp (v.lift.comp (M.mulVecLin.comp (rowColumn t d.f))) -
  (Seven.decodeAt r v.w).comp (v.lift.comp (M.mulVecLin.comp (rowColumn t d.j)))

theorem at_matrix (M : Mat4) (u : r.pairSpace) : v.atMatrix M u = v.residual u M := by
  simp only [atMatrix,LinearMap.sub_apply,LinearMap.comp_apply,readAt_eq,Seven.decodeAt_eq,
    mulVecLin_apply,v.residual_at]

def invisible := v.space ⊓ ⨅ M : v.input, LinearMap.ker (v.atMatrix M.val)

theorem invisible_iff {u : r.pairSpace} :
    u ∈ v.invisible ↔ u ∈ v.space ∧ ∀ M ∈ v.input, v.residual u M = 0 := by
  simp only [invisible,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,v.at_matrix]
  exact ⟨fun h => ⟨h.1,fun M m => h.2 ⟨M,m⟩⟩,fun h => ⟨h.1,fun M => h.2 _ M.property⟩⟩

theorem joint (p : d.Intact) {u : r.pairSpace} (a : u ∈ v.space) {M : Mat4}
    (m : M ∈ v.input) (n : v.residual u M ≠ 0) {w : r.pairSpace} (b : w ∈ v.space) :
    v.input ⊓ LinearMap.ker (v.residual u) ≤ LinearMap.ker (v.residual w) ∧
    v.input.map (v.residual w) ≤ v.input.map (v.residual u) := by
  obtain ⟨x,h⟩ := ((t.pool_iff _).mp (show v.mixed u ∈ t.pool from a)).1.2.2
  obtain ⟨y,k⟩ := ((t.pool_iff _).mp (show v.mixed w ∈ t.pool from b)).1.2.2
  obtain ⟨i,f,e⟩ := v.external p a m n
  have l := v.restriction p h
  exact Blind.shared_line v.input_dim.ge l (v.restriction p k) v.nz m n
    (left_ne_zero_of_mul (by rw [v.outside l f m];exact e)) e

theorem small (p : d.Intact) {u : r.pairSpace} (a : u ∈ v.space) :
    finrank ℂ (v.input.map (v.residual u)) ≤ 1 := by
  obtain ⟨x,h⟩ := ((t.pool_iff _).mp (show v.mixed u ∈ t.pool from a)).1.2.2
  exact (Blind.first v.input_dim.ge (v.restriction p h)).line v.nz

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.joint
#print axioms Rank41.Ten.Vertical.small

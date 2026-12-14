import ScreenBudget
import MovingAxes

/-! # A full plane of three paired rows violates the coefficient ranks -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


theorem lane_screen {D : Submodule ℂ (V × V)} {U : Submodule ℂ V}
    (high : 3 ≤ finrank ℂ D) (nz : ∃ z ∈ U, z ≠ (0 : V))
    (all : ∀ z ∈ U, D ≤ r.rowPairAt z) (i : Fin n) (hi : i ∉ r.I) :
    finrank ℂ (U.map (readoff (r.F.right i))) ≤ 1 := by
  obtain ⟨z,m,nz⟩ := nz
  let L := (LinearMap.snd ℂ V V - r.ratio i • LinearMap.fst ℂ V V).domRestrict D
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    have ef : u.val.2 = r.ratio i • u.val.1 := sub_eq_zero.mp hu
    have l := all z m u.property
    have t := r.rowPairAt_iff.mp l
    rw [ef,vecMulVec_smul,map_smul] at t
    by_contra ne
    have k := r.first_component nz l (fun v => ne (Subtype.ext v))
    exact no_scalar r.correct r.g.detects r.pure.independent _ (vecMulVec_ne_zero nz k) _ t.symm
  have j : U.map (readoff (r.F.right i)) ≤ ann (LinearMap.range L) := by
    rintro _ ⟨x,hx,rfl⟩
    apply ann_iff.mpr
    rintro _ ⟨w,rfl⟩
    have e := congrFun (r.rowPairAt_iff.mp (all x hx w.property)) i
    change ((entries (r.F.right i)).transpose *ᵥ x) ⬝ᵥ
      (w.val.2 - r.ratio i • w.val.1) = 0
    rw [← read_outer',vecMulVec_sub,vecMulVec_smul,map_sub,map_smul,smul_eq_mul,sub_eq_zero,
      ← mul_right_inj' (r.active_nonzero i hi),← mul_assoc,ratio,
      mul_div_cancel₀ _ (r.active_nonzero i hi)]
    exact e
  have p := ann_dim (LinearMap.range L)
  rw [LinearMap.finrank_range_of_inj inj] at p
  exact (Submodule.finrank_mono j).trans ((show ∀ a b : ℕ, 3 ≤ a → a+b=4 → b ≤ 1 by
    intros; omega) _ _ high p)

theorem Mirror.no_triple {r s : Radial 40} (m : r.Mirror s)
    (o : r.Selected) (g : Screened r.F r.y) {D : Submodule ℂ (V × V)}
    (high : 3 ≤ finrank ℂ D) (a : ∀ z ∈ r.axisPlane, D ≤ s.rowPairAt z) : False := by
  obtain ⟨A,N,p,h⟩ := nice_first o.eligible
  apply screens_wide s.F s.correct s.I (by rw [m.silent_eq,o.two]) p
  intro i hi x
  have k := s.lane_screen high ⟨_,r.in_axes 0,r.axis_ne 0⟩ a i hi
  rw [h.images]
  rw [m.flip] at k ⊢
  have u := g (r.i,r.j,i) x
  let T := readoff ((reflect r.F).right i)
  change finrank ℂ ((pencilImage r.A r.N r.y).map T) ≤ 1 at k
  rw [← view_range r.A r.N T r.y] at k
  rw [← view_range r.A r.N T x]
  exact u.trans k

end Rank41.Radial

#print axioms Rank41.Radial.lane_screen
#print axioms Rank41.Radial.Mirror.no_triple

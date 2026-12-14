import JointColumn

/-! # Row spaces determined by two independent column restrictions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


def visit (b : V) := r.E.subtype.comp (r.slice b)

def lanes (z : V) : r.rowPairAt z →ₗ[ℂ] r.pairSpace :=
  ((rowOuter z).comp ((LinearMap.fst ℂ V V).domRestrict (r.rowPairAt z))).codRestrict
    r.pairSpace (fun w => (r.pair_mem _).mpr ⟨_,w.property⟩)

theorem lane_inj {z : V} (nz : z ≠ 0) : Function.Injective (r.lanes z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w e
  have a : vecMulVec z w.val.1 = 0 := congrArg Subtype.val e
  by_contra n
  exact (r.first_component nz w.property (fun p => n (Subtype.ext p)))
    ((vecMulVec_eq_zero.mp a).resolve_left nz)

theorem visit_lane (b z : V) (w : r.rowPairAt z) :
    r.visit b (r.lanes z w) = (b ⬝ᵥ z) • w.val := by
  have e : r.mate (r.lanes z w) = vecMulVec z w.val.2 :=
    r.xinj ((r.mate_eq _).trans (r.rowPairAt_iff.mp w.property).symm)
  change (vecMul b (vecMulVec z w.val.1),vecMul b (r.mate (r.lanes z w))) = _
  rw [e,vecMul_vecMulVec,vecMul_vecMulVec]
  rfl

theorem rowPair_le {b z : V} (ne : b ⬝ᵥ z ≠ 0) : r.rowPairAt z ≤ LinearMap.range (r.visit b) := by
  intro w p
  apply ((LinearMap.range _).smul_mem_iff ne).mp
  exact ⟨_,r.visit_lane b z ⟨w,p⟩⟩

theorem lane_bound {b z x : V} (nz : z ≠ 0) (ind : x ∉ ray z)
    (a : b ⬝ᵥ z = 0) (e : b ⬝ᵥ x = 0) :
    rk (r.visit b) + (finrank ℂ (r.rowPairAt z) + finrank ℂ (r.rowPairAt x)) ≤
      finrank ℂ r.pairSpace := by
  obtain ⟨c,h,k⟩ := independent_test ind
  let L := (r.lanes z).coprod (r.lanes x)
  have j : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨p,q⟩ eq
    change r.lanes z p + r.lanes x q = 0 at eq
    have t := congrArg (r.visit c) eq
    rw [map_add,visit_lane,visit_lane,h,k,zero_smul,one_smul,zero_add,map_zero] at t
    have q0 : q = 0 := Subtype.ext t
    subst q
    rw [map_zero,add_zero] at eq
    exact Prod.ext (r.lane_inj nz (eq.trans (map_zero _).symm)) rfl
  have m : LinearMap.range L ≤ LinearMap.ker (r.visit b) := by
    rintro _ ⟨⟨p,q⟩,rfl⟩
    change r.visit b (r.lanes z p + r.lanes x q) = 0
    rw [map_add,visit_lane,visit_lane,a,e,zero_smul,zero_smul,zero_add]
  have t := Submodule.finrank_mono m
  rw [LinearMap.finrank_range_of_inj j,finrank_prod] at t
  exact (Nat.add_le_add_left t _).trans_eq (r.visit b).finrank_range_add_finrank_ker

end Rank41.Radial

#print axioms Rank41.Radial.lane_bound

import DualMatrices
import NodeBound
import FourSliceBound

/-! # The partial shift on tests over nonzero coordinates -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


abbrev edgePanel := orthMat (LinearMap.range r.edge)
abbrev firstPanel := orthMat r.J

theorem panel_size : finrank ℂ r.E + finrank ℂ r.edgePanel = 16 := by
  have h := orthMat_dim (LinearMap.range r.edge)
  rwa [LinearMap.finrank_range_of_inj r.edge_inj] at h

theorem first_sub : r.firstPanel ≤ r.edgePanel := by
  apply orthMat_anti
  rintro _ ⟨x,rfl⟩
  exact r.from_E x.property

def synth := (out r.F).domRestrict r.activeSpace

theorem synth_full : Function.Surjective r.synth := by
  intro M
  obtain ⟨w,a,b⟩ := r.fills M
  exact ⟨⟨w,(Rank41.off_iff _ _).mpr b⟩,a⟩

def liftTest :=
  (r.synth.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr r.synth_full)).choose

def nextTest : Mat4 →ₗ[ℂ] Mat4 :=
  let u := (r.decode r.P).comp (r.activeSpace.subtype.comp r.liftTest)
  entries.comp ((u.lcomp ℂ ℂ).comp dualMat)

theorem step_test {C : Mat4} (h : C ∈ r.firstPanel)
    {w : Word ℂ (Fin n)} (a : w ∈ r.activeSpace) :
    pairing (r.nextTest C) (out r.F w) = pairing C (r.decode r.P w) := by
  let t := r.liftTest (out r.F w)
  have e : out r.F t.val = out r.F w := LinearMap.congr_fun
    (r.synth.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr r.synth_full)).choose_spec _
  have v : t.val - w ∈ r.S :=
    (r.memS _).mpr ⟨by rw [map_sub,e,sub_self],
      (Rank41.off_iff _ _).mp (r.activeSpace.sub_mem t.property a)⟩
  have k := (orthMat_iff _ _).mp h _ ((r.J_mem _).mpr ⟨_,v,rfl⟩)
  rw [map_sub,map_sub,sub_eq_zero] at k
  rw [nextTest,LinearMap.comp_apply,pairing_entries]
  exact k

theorem test_ratio {C : Mat4} (h : C ∈ r.firstPanel) {i} (hi : i ∉ r.I) :
    pairing (r.F.output i) (r.nextTest C) = r.ratio i * pairing (r.F.output i) C := by
  have k : Pi.single i 1 ∈ r.activeSpace :=
    (Rank41.off_iff _ _).mpr fun j hj => Pi.single_eq_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _
  have a := r.step_test h k
  rwa [(r.on_single i).1,(r.on_single i).2,map_smul,smul_eq_mul,pairing_swap,
    pairing_swap C] at a

theorem test_panel (g : r.Covered) {C : Mat4} (h : C ∈ r.firstPanel) :
    r.nextTest C ∈ r.edgePanel := by
  apply (orthMat_iff _ _).mpr
  rintro _ ⟨z,rfl⟩
  obtain ⟨w,a,b,c⟩ := r.edge_zero g z
  rw [← b,r.step_test h ((Rank41.off_iff _ _).mpr a),c,map_zero]

theorem test_eval (g : r.Covered) {C : Mat4} (h : C ∈ r.firstPanel)
    {u v : V} (e : (u,v) ∈ r.E) : r.nextTest C *ᵥ u = C *ᵥ v := by
  rw [← sub_eq_zero]
  apply dot_tests
  intro z
  obtain ⟨w,a,b,c⟩ := e z (Or.inr g)
  rw [dotProduct_sub,← pairing_outer,← pairing_outer,← b,← c,
    r.step_test h ((Rank41.off_iff _ _).mpr a),sub_self]

end Rank41.Radial

#print axioms Rank41.Radial.step_test
#print axioms Rank41.Radial.test_ratio
#print axioms Rank41.Radial.test_panel
#print axioms Rank41.Radial.test_eval

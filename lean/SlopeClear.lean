import SlopeCut

/-! # A nondegenerate section is a regular direction away from the anchor planes -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart

def Thin := ∃ Z ∈ cut t d.j, Z ≠ 0 ∧ rk (shape 40 d.f Z) ≤ 1

variable {d}

theorem cut_one (p : Plane.Two d.direction) (b : ¬ d.Thin) :
    finrank ℂ (cut t d.j) ≤ 1 := by
  rw [← d.section_dim]
  apply Seven.support_line (D := d.direction) (by rw [show finrank ℂ d.direction = 2 from p];decide)
  · rintro _ ⟨T,h,rfl⟩
    exact symmetric _ ((t.pool_iff _).mp h.1).1
  · rintro _ ⟨T,h,rfl⟩
    exact d.plane_mem h
  rintro _ ⟨T,h,rfl⟩ n
  rw [show finrank ℂ d.direction = 2 from p]
  by_contra! k
  exact b ⟨_,h,fun e => n (by rw [e,map_zero]),Nat.le_of_lt_succ k⟩

theorem cuts_eq {Z : Tensor 40} (k : Z ∈ cut t d.j)
    (u : LinearMap.range (shape 40 d.f Z) = d.direction) :
    (zeroRows r Z).map (firstSlot r).subtype = cuts r d.direction := by
  have a := symmetric d.f ((t.pool_iff _).mp k.1).1
  apply le_antisymm
  · rintro _ ⟨M,p,rfl⟩
    refine ⟨vanishOn_iff.mpr ?_,M.property⟩
    intro x h
    obtain ⟨c,rfl⟩ := u.ge h
    change M.val *ᵥ shape 40 d.f Z c = 0
    apply dot_tests
    intro v
    rw [dotProduct_mulVec,a,shape_eq,zeroRows_iff.mp p,map_zero,dotProduct_zero]
  intro M h
  refine ⟨⟨M,h.2⟩,zeroRows_iff.mpr ?_,rfl⟩
  intro v
  have l := cut_at k (vecMul v M)
  refine d.joint_faith d.joint l.1 ?_ l.2
  apply dot_tests
  intro c
  rw [← shape_eq,a,← dotProduct_mulVec,vanishOn_iff.mp h.1 _ (u.le ⟨c,rfl⟩),dotProduct_zero]

theorem regular_of (p : Plane.Two d.direction) (b : ¬ d.Thin)
    (l : finrank ℂ (cuts r d.direction) ≤ 6) : ∃ Z, d.Regular Z := by
  obtain ⟨Z,k,n⟩ := d.in_cut
  have u : LinearMap.range (shape 40 d.f Z) = d.direction := by
    apply Submodule.eq_of_le_of_finrank_le (d.plane_mem k)
    rw [show finrank ℂ d.direction = 2 from p]
    by_contra! v
    exact b ⟨_,k,n,Nat.le_of_lt_succ v⟩
  refine ⟨Z,k,cut_one p b,d.dim_direction.symm.trans p,?_⟩
  rw [← cuts_eq k u,Submodule.finrank_map_subtype_eq] at l
  apply le_antisymm l
  apply (plane_bound p r).trans
  apply Submodule.finrank_mono
  intro M e
  have x : M.val ∈ cuts r d.direction := by
    refine ⟨vanishOn_iff.mpr (fun a h => ?_),M.property⟩
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp e) ⟨a,h⟩
  obtain ⟨N,j,q⟩ := (cuts_eq k u).ge x
  exact (show N = M from Subtype.ext q) ▸ j

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.regular_of

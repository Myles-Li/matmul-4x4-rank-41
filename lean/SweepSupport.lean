import SweepStack

/-! # A matrix invisible on a word annihilates its column plane -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart

theorem annihilates {x : TenSpace} {M : Mat4} :
    (∀ u, d.term x (vecMul u M) = 0) ↔ (∀ a ∈ d.plane x, M *ᵥ a = 0) := by
  constructor
  · intro h a l
    apply dot_tests
    intro u
    rw [dotProduct_mulVec,dotProduct_comm]
    exact (d.plane_iff x a).mp l _ (h u)
  intro h u
  have k : vecMul u M ∈ ann (d.plane x) := by
    apply ann_iff.mpr
    intro a l
    rw [← dotProduct_mulVec,h _ l,dotProduct_zero]
  rw [plane,ann_ann,LinearMap.mem_ker] at k
  rw [← d.row_family,k,map_zero]

theorem columns (x : TenSpace) (M : Mat4) :
    blocks r.F M (d.term x) ∈ columnsIn (d.plane x) := by
  intro u
  apply (d.plane_iff x _).mpr
  intro a h
  rw [dotProduct_comm,dotProduct_mulVec,blocks_row,h,← readAt_eq,map_zero,zero_dotProduct]

variable {d} {b : V}
theorem Good.covers (g : d.Good b) {x : TenSpace} (z : d.term x b = 0)
    {w : Words 40} (p : Carries r.F r.i r.j (d.term x) w)
    {N : Mat4} (l : N ∈ firstSlot r) (u : Twv.diag r.F N w = 0) :
    d.plane x ≤ LinearMap.ker N.mulVecLin := by
  suffices h : ∀ v, d.term x (vecMul v N) = 0 from
    fun a k => d.annihilates.mp h a k
  intro v
  rw [← d.row_family]
  rw [← map_zero d.row]
  apply congrArg d.row
  apply g.detects
  · exact d.radial_zero (d.row_inj (by rw [d.row_family,z,map_zero])) _
  intro a k
  have h : ∀ q, d.term x (vecMul q (vecMulVec a b)) = 0 := by
    intro q
    rw [vecMul_vecMulVec,map_smul,z,smul_zero]
  change decodeRow r.F _ (d.row (d.family x (vecMul v N))) = 0
  rw [d.row_family,← blocks_row,vecMul_vecMul,word_kills k p h l u,vecMul_zero]

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Good.covers
#print axioms Rank41.Ten.Chart.annihilates

import HorizontalTwoRows

/-! # Recovering the column plane from the recorded blocks -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


variable {v : V} {x : TenSpace} {w : Words 40} {s : Finset (Fin 40)}

theorem Chosen.support (k : Chosen d v b) (n : x ≠ 0)
    (h : d.term x b = 0) (g : d.term x v = 0)
    (q : Carries r.F r.i r.j (d.term x) w) (u : s ⊆ mask r w) :
    Section (perp v) b ≤ carrier (isolated r.F (perp v) s) := by
  let W := isolated r.F (perp v) s
  rw [← k.plane n h g,← ann_ann (carrier _)]
  intro y m
  refine ann_iff.mpr fun c j => (d.plane_iff _ _).mp m c ?_
  rw [← d.row_family,← map_zero d.row]
  apply congrArg d.row
  apply k.good.detects
  · exact d.radial_zero (d.row_inj (by rw [d.row_family,h,map_zero])) _
  intro a f
  have i : ∀ p, d.term x (vecMul p (vecMulVec a b)) = 0 := by
    intro p
    rw [vecMul_vecMulVec,map_smul,h,smul_zero]
  have e := word_eq f q i
  have o : blocks r.F (vecMulVec a b) (d.term x) ∈ W := by
    apply (isolated_iff _ _ _ _).mpr
    constructor
    · have t := d.columns x (vecMulVec a b)
      rw [k.plane n h g] at t
      exact fun z => (t z).1
    intro l z
    obtain ⟨p,r'⟩ := mask_iff.mp (u z)
    have t := congrFun e.symm l
    change ev r.F r.i r.j _ l = r.F.left l _ * w l at t
    rwa [ev,if_neg (fun a => r' (r.ij_subset (by simpa using a))),p,mul_zero] at t
  change decodeRow r.F _ (d.row (d.family x c)) = 0
  rw [d.row_family,← blocks_row]
  apply dot_tests
  intro z
  rw [dotProduct_comm,← dotProduct_mulVec]
  exact ann_iff.mp j _ (all_columns _ o z)

theorem full_carrier (p : Peak W b) (m : finrank ℂ D = 3) (l : W ≤ columnsIn D)
    (a : 2 ≤ finrank ℂ (sectionAt W (perp b))) (j : finrank ℂ (Section D b) = 2)
    (k : Section D b ≤ carrier W) : finrank ℂ (carrier W) = 3 := by
  apply le_antisymm ((Submodule.finrank_mono (carrier_le l)).trans m.le)
  by_contra! q
  have f := Submodule.eq_of_le_of_finrank_le k ((Nat.le_of_lt_succ q).trans j.ge)
  have h : W ≤ columnsIn (perp b) := fun M e z => (f.ge (all_columns _ e z)).2
  have c := p.section m l
  unfold sectionAt at c a
  rw [inf_eq_left.mpr h] at c a
  omega

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.Chosen.support
#print axioms Rank41.Ten.Horizontal.full_carrier

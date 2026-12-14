import VerticalUnique

/-! # No nonzero second input is supported entirely on the flat labels -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

theorem detect_row (p : d.Intact) {j : V}
    (h : ∀ i ∉ v.flat, r.F.right i (vecMulVec v.z j) = 0) : j = 0 := by
  by_contra n
  have b : Blind r v.z v.input (ray j) := by
    refine ⟨v.input_dim.ge.trans (Nat.le_add_right _ _),?_⟩
    intro M m w l
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp l
    funext i
    rw [send_apply]
    by_cases a : i ∈ v.flat
    · rw [(v.flat_iff i).mp a _ m,zero_mul];rfl
    rw [show vecMulVec v.z (c • j) = c • vecMulVec v.z j from map_smul (rowOuter v.z) c j,
      map_smul,h i a,smul_zero,mul_zero]
    rfl
  obtain ⟨u,k,M,m,e⟩ := v.visible p
  obtain ⟨x,g⟩ := ((t.pool_iff _).mp (show v.mixed u ∈ t.pool from k)).1.2.2
  obtain ⟨i,a,f⟩ := v.external p k m e
  apply f
  have l : v.residual u M ∈ ray j := b.extends_line (v.restriction p g) v.nz (in_ray _) n ⟨M,m,rfl⟩
  exact (show ray j ≤ LinearMap.ker ((r.F.right i).comp (rowOuter v.z)) from
    (Submodule.span_singleton_le_iff_mem _ _).mpr (h i a)) l

theorem detect (p : d.Intact) {B : Mat4} (h : ∀ i ∉ v.flat, r.F.right i B = 0) : B = 0 := by
  have a (M : Mat4) (m : M ∈ v.input) : M * B = 0 := by
    rw [← recover _ r.correct]
    suffices send r.F M B = 0 by rw [this,map_zero]
    funext i
    rw [send_apply]
    by_cases l : i ∈ v.flat
    · rw [(v.flat_iff _).mp l M m,zero_mul];rfl
    rw [h i l,mul_zero];rfl
  have e : B = vecMulVec v.z (vecMul r.y B) := by
    apply Matrix.mulVec_injective
    funext x
    rw [outer_apply,← dotProduct_mulVec]
    apply sub_eq_zero.mp
    apply too_wide (show 9 ≤ finrank ℂ v.input by rw [v.input_dim];decide) v.nz
      ((dotProduct_comm _ _).trans v.norm) _ (fun _ k => k.2)
    · intro M m
      rw [mulVec_sub,mulVec_smul,show M *ᵥ v.z = 0 from m.2,smul_zero,
        mulVec_mulVec,a M m,zero_mulVec,sub_zero]
    rw [dotProduct_comm, dotProduct_sub,dotProduct_smul,v.norm,smul_eq_mul,mul_one,sub_self]
  have k := v.detect_row (j := vecMul r.y B) p (fun i f => by rw [← e];exact h i f)
  exact e.trans (by rw [k,vecMulVec_zero])

theorem eight (p : d.Intact) : v.flat.card ≤ 8 := by
  have h : v.hidden = ⊥ := eq_bot_iff.mpr fun B b =>
    v.detect p fun i n => ((isolated_iff _ _ _ B).mp b).2 _ (Finset.mem_compl.mpr n)
  have k := v.flat_card
  rw [h,finrank_bot,add_zero] at k
  exact k

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.detect
#print axioms Rank41.Ten.Vertical.eight

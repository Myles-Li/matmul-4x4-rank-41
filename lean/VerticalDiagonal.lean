import VerticalSymmetry

/-! # Applying multiplication to the pure and mixed word identities -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

theorem raw_record {M : Mat4} (m : M ∈ firstSlot r) (B : Mat4) :
    raw r.F M (Slc.record r.F r.i r.j B) = M * B := by
  rw [Twv.raw,LinearMap.comp_apply,Slc.diag_record (first_iff.mp m),recover _ r.correct]

theorem cross {s : Datum 40} {x : Words 40} (a : s ∈ t.sliceSpace)
    (h : Carries r.F r.i r.j (rowTerm v.z s) x) {M : Mat4} (m : M ∈ firstSlot r) (b : V) :
    raw r.F M (Twv.diag r.F (v.lift b) x) = vecMulVec (M *ᵥ v.z) (decodeRow r.F (v.lift b) s) +
      vecMulVec b (decodeRow r.F M s) + s.2 b M := by
  rw [v.pure_lift h,map_add,raw_record m,mul_vecMulVec,
    ((t.slice_iff _).mp a).1.2.2.2 _ (first_iff.mp m),add_assoc]

theorem twice {u : r.pairSpace} {l : Words 40} (g : u ∈ v.space)
    (c : Carries r.F r.i r.j (v.mixed u) l) {M : Mat4} (m : M ∈ firstSlot r) :
    raw r.F M (Twv.diag r.F M l) = 2 •
      (vecMulVec (M *ᵥ v.z) (decodeRow r.F M (t.base u)) +
       (vecMulVec (M *ᵥ rowColumn t d.f u) (decodeRow r.F M v.s) + v.s.2 (M *ᵥ rowColumn t d.f u) M) +
       (vecMulVec (M *ᵥ rowColumn t d.j u) (decodeRow r.F M v.w) + v.w.2 (M *ᵥ rowColumn t d.j u) M)) := by
  have e := first_iff.mp m
  rw [c _ e,map_add]
  change raw _ _ (Slc.record _ _ _ (blocks _ M (rowTerm v.z (t.base u) +
    rowTerm (rowColumn t d.f u) v.s + rowTerm (rowColumn t d.j u) v.w))) +
    raw _ _ (stack M (rowTerm v.z (t.base u) + rowTerm (rowColumn t d.f u) v.s +
    rowTerm (rowColumn t d.j u) v.w)) = _
  rw [raw_record m,stack_add,stack_add,stack_term,stack_term,stack_term,
    block_add,block_add,blocks_term,blocks_term,blocks_term,mul_add,mul_add,mul_vecMulVec,
    mul_vecMulVec,mul_vecMulVec,map_add,map_add,(t.base_legal u).2.2.2 _ e,
    ((t.slice_iff _).mp v.sx).1.2.2.2 _ e,((t.slice_iff _).mp v.wx).1.2.2.2 _ e,v.mixed_corr g]
  abel

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.cross
#print axioms Rank41.Ten.Vertical.twice

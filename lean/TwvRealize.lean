import TwvGrow

/-! # Realization of the extended coefficient on the paired rows -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem commute_scale (M N : Mat4) (w : Words n) :
    r.decode M (r.scale N w) = r.decode N (r.scale M w) := by
  unfold Radial.decode
  simp only [LinearMap.comp_apply]
  congr 1
  funext i
  rw [scale_apply,scale_apply,scale_apply,scale_apply,mul_left_comm]

namespace Frame
variable (t : Frame r)

def adjVec (r : Radial n) (a c : V) : V :=
  r.A (vecMulVec a c) • r.d + r.N (vecMulVec a c) • r.e

theorem surface_action (r : Radial n) (a c : V) (B : Mat4) :
    r.surface c a * B =
      vecMulVec a (vecMul c B) - vecMulVec (adjVec r a c) (vecMul r.y B) := by
  rw [r.surface_apply,r.adjust_eq,Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.smul_mul,vecMulVec_mul,vecMulVec_mul,vecMulVec_mul,adjVec,
    add_vecMulVec,smul_vecMulVec,smul_vecMulVec,sub_add_eq_sub_sub]

def diffWord (c a : V) (v : t.sys) := r.scale (r.surface c a) (t.w v) +
  t.lift (adjVec r a c) (t.lead v) -
  send r.F r.X (vecMulVec r.v (t.R (r.surface c a) (t.lead v)))

theorem diff_out (f : t.ZeroCorrection) (c a : V) (v : t.sys) :
    out r.F (t.diffWord c a v) = vecMulVec a (vecMul c (t.left v)) := by
  rw [diffWord,map_sub,map_add,t.lift_out,recover _ r.correct,vecMulVec_mul,vecMul_vecMulVec,
    r.yv,one_smul,← show r.decode (r.surface c a) (t.w v) = out r.F (r.scale (r.surface c a) (t.w v)) from rfl,
    t.w_eq,map_add,r.decode_x _ (r.surface_off t.cov _ _),surface_action,
    (t.initial v).1,t.augmented f (M := r.surface c a) (r.adjust_A _) (r.adjust_N _)]
  abel

theorem diff_shift (f : t.ZeroCorrection) (c a : V) (v : t.sys) :
    r.decode r.P (t.diffWord c a v) = vecMulVec a (vecMul c (t.right v)) := by
  rw [diffWord,map_sub,map_add,t.augmented f (M := r.P) r.pure.ap r.pure.np,
    r.decode_x _ (r.g.pure_respects r.pure),vecMulVec_mul,vecMul_vecMulVec,
    r.yv,one_smul,commute_scale,t.w_shift,map_add,
    r.decode_x _ (r.surface_off t.cov _ _),surface_action,
    (t.initial v).2,t.augmented f (M := r.surface c a) (r.adjust_A _) (r.adjust_N _)]
  abel

theorem all_rows (f : t.ZeroCorrection) (c : V) (v : t.sys) :
    (vecMul c (t.left v),vecMul c (t.right v)) ∈ r.E := by
  intro a _
  refine ⟨t.diffWord c a v,?_,t.diff_out f c a v,t.diff_shift f c a v⟩
  intro i hi
  simp [diffWord,t.w_off _ hi,t.lift_off _ _ hi,r.silent _ hi]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.all_rows

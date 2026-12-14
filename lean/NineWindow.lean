import NineVisible

/-! # Three dual directions annihilate the shared motion -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


def window (t : Twv.Frame r) (s : Radial 40) := LinearMap.ker (t.res.comp (t.A s.p))

theorem window_dim (t : Twv.Frame r) (k : finrank ℂ (LinearMap.ker t.res) = 3) (s : Radial 40) :
    3 ≤ finrank ℂ (window t s) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Bil)
  have e := t.res.finrank_range_add_finrank_ker
  have a := (t.res.comp (t.A s.p)).finrank_range_add_finrank_ker
  have l := Submodule.finrank_mono (show LinearMap.range (t.res.comp (t.A s.p)) ≤ LinearMap.range t.res from by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩)
  unfold window
  omega

def token (t : Twv.Frame r) (s : Radial 40) : window t s →ₗ[ℂ] Words 40 :=
  (LinearMap.applyₗ r.x).comp ((LinearMap.fst ℂ _ _).comp (t.base.comp (window t s).subtype))

variable (m : r.Mirror s) (t : Twv.Frame r)
include m

theorem token_zero (u : window t s) : s.both ≤ LinearMap.ker
    ((dotProductBilin ℂ ℂ (token t s u)).domRestrict s.S) := by
  apply sup_le
  · rintro _ ⟨C,rfl⟩
    change (t.base u.val).1 r.x ⬝ᵥ send s.F s.X C.val = 0
    rw [dual_word m,Radial.X,m.sx,m.sy,tr_outer,at_outer _ _ _ _ (Slc.X_open r),
      pairing_outer,dotProduct_mulVec,← m.sy,show vecMul s.y C.val = 0 from C.property,
      zero_dotProduct]
  rintro _ ⟨C,rfl⟩
  change (t.base u.val).1 r.x ⬝ᵥ send s.F s.P C.val = 0
  have k : pulse 40 s.p (t.base u.val) = 0 := (pulse_base t _ _).trans u.property
  rw [dual_word m,Radial.P,m.sy,tr_outer,(t.base_legal _).2.2.2 (vecMulVec r.x s.p) m.scores r.x,
    pulse_zero k,add_zero,pairing_outer,dotProduct_mulVec,← m.sy,
    show vecMul s.y C.val = 0 from C.property,zero_dotProduct]

theorem quiet_zero (u : window t s) (C : s.quiet r.p) :
    token t s u ⬝ᵥ (s.rep r.p C.val).val = 0 := by
  change (t.base u.val).1 r.x ⬝ᵥ s.raw r.p C.val.val = 0
  rw [Radial.raw,LinearMap.sub_apply,LinearMap.comp_apply,correction,LinearMap.comp_apply,
    atRow_apply,show vecMul r.p C.val.val = 0 from C.property,map_zero,map_zero,sub_zero,
    dual_word m,Bnd.qdir m.reverse,show trMat (trMat r.P) = r.P from rfl,Radial.P,
    at_outer _ _ _ _ (Slc.P_open r),pairing_outer,dotProduct_mulVec,← m.sy,
    show vecMul s.y C.val.val = 0 from C.val.property,zero_dotProduct]

end Rank41.Nine

#print axioms Rank41.Nine.window_dim
#print axioms Rank41.Nine.token_zero
#print axioms Rank41.Nine.quiet_zero

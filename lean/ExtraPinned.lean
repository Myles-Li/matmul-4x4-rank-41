import ExtraFixed

/-! # Recovering the support of the extra word from a radial value -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


def within (w : Words n) := mask {i | w i ≠ 0}

namespace Point
variable {s : Split r} (p : Point r s b)
include p

theorem difference (q : PeakAt r b) (four : Four r b) (fix : s.Fixed b)
    (m : B ∈ r.onPlane b) (nb : B ≠ 0) :
    (∀ w ∈ r.realWords, w ∈ within s.k → w = 0) ∧
      ∀ x : T, s.coefficient b B x = 0 → r.scale (r.panel b x) s.k ∈ line s.k := by
  obtain ⟨v,nv,a,t,nt,z⟩ := p.sparse q four m nb
  let I := {i | v.val i ≠ 0}
  have no (w) (hw : w ∈ r.realWords) (k : w ∈ mask I) : w = 0 := by
    by_contra nw
    apply nt
    apply physical_test p.g p.nrm hw nw
    intro i
    by_cases hi : v.val i = 0
    · rw [k i (show i ∉ I from fun e => e hi),mul_zero]
    have h := congrFun z i
    rw [panel_at,Pi.zero_apply] at h
    rw [(mul_eq_zero.mp h).resolve_left hi,zero_mul]
  have pin (x : T) (hx : s.coefficient b B x = 0) :
      panelMap r b v.val x ∈ line s.k := by
    apply fix.pinned no (a.high p.g _ (p.tied_zero m nb) hx)
    intro i hi
    rw [panel_at,show v.val i = 0 from not_ne_iff.mp hi,zero_mul]
  let U := panelMap r b v.val (radial 1 0)
  have e (i : Fin n) : U i = v.val i * r.F.left i r.X := by
    unfold U
    rw [panel_at,reads_apply,panel_unit]
  have eq (x : T) : r.scale (r.panel b x) U = panelMap r b v.val x := by
    funext i
    rw [scale_apply,e,panel_at,reads_apply]
    by_cases hi : i ∈ r.I
    · rw [v.property i hi,zero_mul,mul_zero,zero_mul]
    rw [mul_left_comm,div_mul_cancel₀ _ (r.active_nonzero i hi)]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (pin _ (s.radial_zero 1 0))
  change c • s.k = U at hc
  have nc : c ≠ 0 := by
    intro j
    rw [j,zero_smul] at hc
    apply nv
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ r.I
    · exact v.property _ hi
    exact (mul_eq_zero.mp ((e i).symm.trans (congrFun hc.symm i))).resolve_right
      (r.active_nonzero _ hi)
  constructor
  · intro w hw mw
    apply no _ hw
    intro i hi
    apply mw
    have h := congrFun hc i
    rw [Pi.smul_apply,e,show v.val i = 0 from not_ne_iff.mp hi,zero_mul] at h
    exact not_ne_iff.mpr ((smul_eq_zero.mp h).resolve_left nc)
  intro x hx
  apply (Submodule.smul_mem_iff _ nc).mp
  rw [← map_smul,hc,eq]
  exact pin _ hx

end Point

end Rank41.Extra

#print axioms Rank41.Extra.Point.difference

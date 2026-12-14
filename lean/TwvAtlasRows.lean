import TwvAtlas
import TwvScore

/-! # The two active coefficient rows of the lifted pencil -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Atlas
variable (b : Atlas r)

abbrev s : Datum n := b.toBand.row (1,0)
abbrev t : Datum n := b.toBand.row (0,1)

theorem split (v : V) :
    b.toBand.row.comp (b.tensor v) =
      rowTerm (b.C *ᵥ v) b.s + rowTerm (b.D *ᵥ v) b.t := by
  apply LinearMap.ext
  intro c
  rw [LinearMap.comp_apply,b.coord,LinearMap.add_apply,rowTerm_eq,rowTerm_eq,s,t,
    ← map_smul,← map_smul,← map_add]
  congr 1
  exact Prod.ext (by simp) (by simp)

def rows : Mat4 →ₗ[ℂ] PlaneRows :=
  (b.toFrame.coreRow.flip (b.J (1,0))).prod (b.toFrame.coreRow.flip (b.J (0,1)))

theorem rows_eq (M : Mat4) : b.rows M = readTwo r.F b.s b.t M := by
  unfold readTwo s t Band.row
  rw [LinearMap.comp_apply,LinearMap.comp_apply,b.toFrame.base_decode,b.toFrame.base_decode]
  rfl

abbrev W := dropped r b.rows

theorem killed {M : Mat4} (h : M ∈ b.W) (x : Two)
    (z : M *ᵥ b.C *ᵥ b.seed x = 0) (w : M *ᵥ b.D *ᵥ b.seed x = 0) :
    send r.F M (b.J x).val = 0 := by
  have e : b.toFrame.field (b.J x) = b.toBand.row.comp (b.tensor (b.seed x)) := by
    apply LinearMap.ext
    intro c
    rw [LinearMap.comp_apply,b.seed_eq,Band.row,LinearMap.comp_apply,
      b.toBand.action_eq,b.toFrame.field_eq]
  have u := b.toFrame.field_carried b.two (b.J x)
  rw [e,b.split] at u
  have v : b.rows M = 0 := h.2
  rw [b.rows_eq] at v
  have a : decodeRow r.F M b.s = 0 := congrArg Prod.fst v
  have d : decodeRow r.F M b.t = 0 := congrArg Prod.snd v
  have m : OpenSlot r.F r.i r.j M := first_iff.mp h.1
  have eq := pair_identity u m
  rw [z,w,map_zero,map_zero,zero_add,a,d,vecMulVec_zero,vecMulVec_zero,zero_add,
    add_zero] at eq
  rw [← strip_pack] at eq
  have f : ev r.F r.i r.j 0 = 0 := by funext i; simp [ev]
  rw [f] at eq
  funext i
  change _ = (0 : ℂ)
  by_cases q : r.F.left i r.X = 0
  · rw [send_apply,b.toFrame.cov _ m.1 m.2 _ q,zero_mul]
  exact (mul_eq_zero.mp (congrFun eq i)).resolve_left (inv_ne_zero q)

end Atlas

end Rank41.Twv

#print axioms Rank41.Twv.Atlas.split
#print axioms Rank41.Twv.Atlas.rows_eq
#print axioms Rank41.Twv.Atlas.killed

import TwvClearLeft

/-! # Independence of uncorrected words over two output directions -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


namespace Frame
variable (t : Frame r)

def doubles (x y : V) : (t.nullRows × t.nullRows) →ₗ[ℂ] Words 40 where
  toFun u := (t.base u.1.val).1 x + (t.base u.2.val).1 y
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,LinearMap.add_apply]
    abel
  map_smul' c a := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,map_smul,LinearMap.smul_apply,
      RingHom.id_apply,smul_add]

theorem doubles_eq (x y : V) {M : Mat4} (h : M ∈ firstSlot r) (u : t.nullRows × t.nullRows) :
    raw r.F M (t.doubles x y u) =
      vecMulVec x (t.coreRow M u.1.val) + vecMulVec y (t.coreRow M u.2.val) := by
  have a (w : t.nullRows) : Plain r.F r.i r.j (t.base w.val) :=
    (t.plain_iff w.val).mpr ((t.null_iff w.val).mp w.property)
  change raw r.F M ((t.base u.1.val).1 x + (t.base u.2.val).1 y) = _
  rw [map_add,
    (a u.1).raw_eq (first_iff.mp h),(a u.2).raw_eq (first_iff.mp h),t.base_decode,t.base_decode]

theorem double_inj {x y : V} (g : Saving r x y) (u : t.nullRows × t.nullRows)
    (z : ∀ i ∉ r.I, t.doubles x y u i = 0) : u = 0 := by
  have e : t.doubles x y u = 0 := by
    funext i
    by_cases h : i ∈ r.I
    · change strip r _ i + strip r _ i = 0
      simp only [strip_apply,r.silent i h,_root_.inv_zero,zero_mul,add_zero]
    exact z i h
  have a (M) (h : OpenSlot r.F r.i r.j M) :
      vecMulVec x (t.coreRow M u.1.val) + vecMulVec y (t.coreRow M u.2.val) = 0 := by
    rw [← t.doubles_eq x y (first_iff.mpr h),e,map_zero]
  have v : u.2.val = 0 := by
    by_contra n
    obtain ⟨M,m,l⟩ := t.nonzero_row n
    apply g.away
    have b := eq_neg_of_add_eq_zero_right (a M m)
    rw [← vecMulVec_neg] at b
    exact column_ray b l
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext v)
  change u.1.val = 0
  by_contra n
  obtain ⟨M,m,l⟩ := t.nonzero_row n
  have p := a M m
  rw [v,map_zero,vecMulVec_zero,add_zero,vecMulVec_eq_zero] at p
  have j := p.resolve_right l
  obtain ⟨d,e,h⟩ := g.full
  have a : r.A (vecMulVec x d) = 1 := h.ad
  rw [j,zero_vecMulVec,map_zero] at a
  exact zero_ne_one a

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.double_inj

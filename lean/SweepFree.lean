import SweepSupport

/-! # A fixed support test detects nonzero inputs -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


def Captures (t : Twv.Frame r) (W : Submodule ℂ Mat4) :=
  ∀ T ∈ t.pool, ∀ M ∈ firstSlot r, (∀ u, T (vecMul u M) = 0) → blocks r.F M T ∈ W

def blockMap (r : Radial 40) (T : Tensor 40) : Mat4 →ₗ[ℂ] Mat4 where
  toFun M := blocks r.F M T
  map_add' M N := by
    ext i j
    have a := map_add (Seven.decodeAt r (T (Seven.axis i))) M N
    rw [Seven.decodeAt_eq,Seven.decodeAt_eq,Seven.decodeAt_eq] at a
    exact congrFun a j
  map_smul' c M := by
    ext i j
    have a := map_smul (Seven.decodeAt r (T (Seven.axis i))) c M
    rw [Seven.decodeAt_eq,Seven.decodeAt_eq] at a
    exact congrFun a j

namespace Chart
variable {d} {b : V}

theorem Good.faithful (g : d.Good b) {x : TenSpace} (z : d.term x b = 0)
    (q : ∀ I : Seven.Bad r, ¬ d.plane x ≤ I.space)
    {M : Mat4} (l : M ∈ firstSlot r) (h : ∀ u, d.term x (vecMul u M) = 0)
    (k : blocks r.F M (d.term x) = 0) : M = 0 := by
  obtain ⟨w,p⟩ := ((t.pool_iff _).mp (d.term_mem x)).1.2.2
  have e := word_eq l p h
  rw [k,map_zero] at e
  by_contra n
  have a : Seven.Blind r {i | w i ≠ 0} := by
    refine ⟨⟨M,l⟩,n,?_⟩
    intro i m
    exact (mul_eq_zero.mp (show r.F.left i M * w i = 0 from congrFun e i)).resolve_right m
  let I : Seven.Bad r := ⟨_,a⟩
  apply q I
  apply g.covers z p I.test.property
  funext i
  change r.F.left i I.test.val * w i = 0
  by_cases m : w i = 0
  · rw [m,mul_zero]
  rw [show r.F.left i I.test.val = 0 from I.property.choose_spec.2 i m,zero_mul]

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Good.faithful

import QuintWeight

/-! # The two-dimensional upper bound on the kernel -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


abbrev tests (r : Radial 40) := r.score.prod r.scoreN

theorem test_size (a : r.Strong) : finrank ℂ (LinearMap.ker (tests r)) = 2 := by
  obtain ⟨u,v,p⟩ := a.row
  have h := (tests r).finrank_range_add_finrank_ker
  have s : Function.Surjective (tests r) := p.onto
  rw [LinearMap.range_eq_top.mpr s,finrank_top,finrank_prod,finrank_self,dimV] at h
  omega

theorem pair_weight (cov : r.Covered) {x : Domain r} (h : shift r x = 0) (B : r.pairSpace) :
    x.2.val * B.val = x.1.val * r.mate B := by
  rw [← recover r.F r.correct,← recover r.F r.correct]
  apply congrArg
  funext i
  have z := congrFun (r.mate_eq B) i
  rw [send_apply,send_apply] at z ⊢
  have e : r.F.left i x.2.val = r.ratio i * r.F.left i x.1.val :=
    sub_eq_zero.mp (congrFun h i)
  rw [e,mul_right_comm]
  by_cases j : i ∈ r.I
  · rw [ratio,r.silent i j,div_zero,zero_mul]
    simp [Pencil2.label_off (r := r) cov x.1.property j]
  have k : r.ratio i * r.F.right i B.val = r.F.right i (r.mate B) := by
    rw [ratio,div_mul_eq_mul_div,← z,mul_div_cancel_left₀ _ (r.active_nonzero _ j)]
  rw [k,mul_comm]

namespace Case
variable (a : Case r s)
include a

theorem aligned {C : Mat4} (t : Total r C) (d : 7 ≤ finrank ℂ (envelope r))
    {x : Domain r} (h : weighted r C x = 0) {u : V} (l : u ⬝ᵥ r.x = 1) :
    x.1.val = vecMulVec r.x (vecMul u x.1.val) ∧ x.2.val = vecMulVec r.p (vecMul u x.1.val) := by
  have col (b : V) :
      x.1.val *ᵥ b = vecMulVec r.x (vecMul u x.1.val) *ᵥ b ∧
      x.2.val *ᵥ b = vecMulVec r.p (vecMul u x.1.val) *ᵥ b := by
    obtain ⟨c,j,k⟩ := a.unique (read_link a.front.cov t h b) d
    rw [outer_apply,outer_apply,← dotProduct_mulVec,j,k,dotProduct_smul,l,smul_eq_mul,mul_one]
    exact ⟨rfl,rfl⟩
  exact ⟨Matrix.mulVec_injective (funext fun b => (col b).1),
    Matrix.mulVec_injective (funext fun b => (col b).2)⟩

theorem kernel {C : Mat4} (t : Total r C) (d : 7 ≤ finrank ℂ (envelope r))
    (P : Submodule ℂ V)
    (g : ∀ x : Domain r, weighted r C x = 0 → ∀ z,
      x.1.val = vecMulVec r.x z → x.2.val = vecMulVec r.p z → z ∈ P) :
    finrank ℂ (LinearMap.ker (weighted r C)) ≤ finrank ℂ P := by
  obtain ⟨u,j⟩ := normalized_dot r.g.toFrame.left_ne
  have l := (dotProduct_comm u r.x).trans j
  let K := LinearMap.ker (weighted r C)
  let f := ((atRow u).comp ((firstSlot r).subtype.comp
    (LinearMap.fst ℂ (firstSlot r) (firstSlot r)))).domRestrict K
  have e (x : K) : x.val.1.val = vecMulVec r.x (f x) ∧ x.val.2.val = vecMulVec r.p (f x) :=
    a.aligned t d x.property l
  have i : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Prod.ext (Subtype.ext (by rw [(e x).1,(e y).1,h]))
      (Subtype.ext (by rw [(e x).2,(e y).2,h])))
  have b : LinearMap.range f ≤ P := by
    rintro _ ⟨x,rfl⟩
    exact g _ x.property _ (e x).1 (e x).2
  have m := Submodule.finrank_mono b
  rwa [LinearMap.finrank_range_of_inj i] at m

end Case

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.kernel
#print axioms Rank41.Radial.Quint.pair_weight

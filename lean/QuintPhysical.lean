import QuintWeightRanks

/-! # Two physical evaluations on the common row plane -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


abbrev Block (r : Radial 40) := rowsIn r.W

theorem block_size (r : Radial 40) : finrank ℂ (Block r) = 4 * finrank ℂ r.W := by
  let T := columnsIn r.W
  have l : T.map trMat ≤ Block r := by
    rintro _ ⟨x,m,rfl⟩ v
    rw [show trMat x = x.transpose from rfl,vecMul_transpose]
    exact m v
  have p := Submodule.finrank_mono l
  have j : Function.Injective (trMat.domRestrict T) := by
    intro M N e
    exact Subtype.ext (Matrix.transpose_injective e)
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj j,columns_dim] at p
  exact le_antisymm (row_ceiling _) p

abbrev Inputs (r : Radial 40) := Block r × Block r

def physical (r : Radial 40) : Inputs r →ₗ[ℂ] Words 40 :=
  let v := (rightData r).domRestrict (Block r)
  (r.scale r.P).comp (v.comp (LinearMap.fst ℂ _ _)) -
    (r.scale r.X).comp (v.comp (LinearMap.snd ℂ _ _))

theorem physical_eq (x : Inputs r) (i : Fin 40) :
    physical r x i = r.F.left i r.P / r.F.left i r.X * r.F.right i x.1.val -
      r.F.left i r.X / r.F.left i r.X * r.F.right i x.2.val := rfl

theorem physical_off (x : Inputs r) : physical r x ∈ supportedOff r.I := by
  apply (Rank41.off_iff _ _).mpr
  intro i h
  rw [physical_eq,r.silent _ h,div_zero,div_zero,zero_mul,zero_mul,sub_zero]

theorem physical_read (x : Inputs r) :
    diag r.F r.X (physical r x) = send r.F r.P x.1.val - send r.F r.X x.2.val := by
  funext i
  change r.F.left i r.X * physical r x i = send r.F r.P x.1.val i - send r.F r.X x.2.val i
  rw [physical_eq,send_apply,send_apply]
  by_cases h : i ∈ r.I
  · rw [r.g.pure_respects r.pure i (r.silent i h),r.silent i h]
    simp
  rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ (r.active_nonzero i h),
    div_self (r.active_nonzero i h),one_mul]

abbrev Couples (r : Radial 40) := LinearMap.ker (physical r)

def firstInput (r : Radial 40) : Couples r →ₗ[ℂ] Mat4 :=
  (Block r).subtype.comp ((LinearMap.fst ℂ (Block r) (Block r)).domRestrict (Couples r))

theorem coupled (x : Couples r) : send r.F r.X x.val.2.val = send r.F r.P x.val.1.val := by
  have k := physical_read x.val
  rw [LinearMap.mem_ker.mp x.property,map_zero] at k
  exact (sub_eq_zero.mp k.symm).symm

theorem first_injective (r : Radial 40) : Function.Injective (firstInput r) := by
  intro x y h
  have j : x.val.1.val = y.val.1.val := h
  refine Subtype.ext (Prod.ext (Subtype.ext j) (Subtype.ext (r.xinj ?_)))
  rw [coupled,coupled,j]

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.physical_read
#print axioms Rank41.Radial.Quint.first_injective

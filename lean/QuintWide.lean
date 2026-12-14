import QuintPatch

/-! # The second readings on matrices annihilating a given vector -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


abbrev Wide (v : V) := LinearMap.ker (atCol v)

def blend (r : Radial 40) (v : V) : Wide v × Wide v →ₗ[ℂ] Words 40 :=
  let f := (rightData r).domRestrict (Wide v)
  (r.scale r.P).comp (f.comp (LinearMap.fst ℂ _ _)) -
    (r.scale r.X).comp (f.comp (LinearMap.snd ℂ _ _))

variable {v : V}

theorem blend_eq (x : Wide v × Wide v) (i : Fin 40) :
    blend r v x i = r.ratio i * r.F.right i x.1.val -
      r.F.left i r.X / r.F.left i r.X * r.F.right i x.2.val := rfl

theorem blend_off : LinearMap.range (blend r v) ≤ supportedOff r.I := by
  rintro _ ⟨x,rfl⟩
  apply (Rank41.off_iff _ _).mpr
  intro i h
  rw [blend_eq,ratio,r.silent _ h,div_zero,div_zero,zero_mul,zero_mul,sub_zero]

theorem blend_read {x : Wide v × Wide v} (m : x ∈ LinearMap.ker (blend r v)) :
    send r.F r.X x.2.val = send r.F r.P x.1.val := by
  funext i
  have h : blend r v x i = 0 := congrFun (LinearMap.mem_ker.mp m) i
  rw [blend_eq,ratio] at h
  rw [send_apply,send_apply]
  by_cases t : i ∈ r.I
  · rw [r.g.pure_respects r.pure i (r.silent i t),r.silent i t,zero_mul,zero_mul]
  rw [div_self (r.active_nonzero _ t),one_mul,sub_eq_zero] at h
  rw [← h,← mul_assoc,mul_div_cancel₀ _ (r.active_nonzero _ t)]

theorem wide_dim (n : v ≠ 0) : finrank ℂ (Wide v) = 12 := by
  have p := (atCol v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto_column n),finrank_top,dimV,dimM] at p
  exact Nat.add_left_cancel (n := 4) p

theorem Case.budget (a : Case r s) (n : v ≠ 0) :
    finrank ℂ (orth r (LinearMap.range (blend r v))) ≤ 19 := by
  let K := LinearMap.ker (blend r v)
  let f := (Wide v).subtype.comp ((LinearMap.fst ℂ (Wide v) (Wide v)).domRestrict K)
  have inj : Function.Injective f := by
    intro x y h
    have j : x.val.1.val = y.val.1.val := h
    refine Subtype.ext (Prod.ext (Subtype.ext j) (Subtype.ext (r.xinj ?_)))
    rw [blend_read x.property,blend_read y.property,j]
  have l : LinearMap.range f ≤ r.pairSpace := by
    rintro _ ⟨x,rfl⟩
    exact (r.pair_mem _).mpr ⟨_,blend_read x.property⟩
  have q := Submodule.finrank_mono l
  rw [LinearMap.finrank_range_of_inj inj,a.pairs,a.five] at q
  have h := (blend r v).finrank_range_add_finrank_ker
  rw [finrank_prod,wide_dim n] at h
  have k := orth_size (A := LinearMap.range (blend r v)) a.chosen.two blend_off
  unfold K at q
  omega

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.blend_read
#print axioms Rank41.Radial.Quint.Case.budget

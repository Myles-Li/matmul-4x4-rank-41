import QuintUnique

/-! # The joint columns of the input pairs span the radial hyperplane -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

namespace Case
variable (a : Case r s)
include a


theorem total {z : V} (h : ∀ B : r.pairSpace, B ∈ r.onPlane z) : z ∈ ray r.y := by
  by_contra w
  have l := free_row_iff.mpr w
  let U := normalSpace r.y z
  have d : finrank ℂ U = 2 := dim_normalSpace r.g.toFrame.right_ne l
  obtain ⟨D,k⟩ := Submodule.exists_isCompl U
  have g := Submodule.finrank_add_eq_of_isCompl k
  rw [d,dimV] at g
  have r0 : finrank ℂ D = 2 := by omega
  let : Nontrivial D := finrank_pos_iff.mp (show 0 < finrank ℂ D by omega)
  obtain ⟨x,n⟩ := exists_ne (0 : D)
  obtain ⟨y,t⟩ := Twv.Pencil2.another r0 x n
  have inj (v : D) (nv : v ≠ 0) : Function.Injective (r.slice v.val) := by
    have m : normalPair r.y z v.val :=
      normal_iff.mpr fun e => nv (Subtype.ext (Submodule.disjoint_def.mp k.disjoint _ e v.property))
    apply (injective_iff_map_eq_zero _).mpr
    intro B b
    exact Extn.transverse_zero r a.no l m (h B) b
  rcases singular_member (r.slice x.val) (r.slice y.val)
    (by rw [a.pairs,a.five];decide) a.pairs.ge with ⟨B,b,p⟩|⟨c,B,b,p⟩
  · exact b (inj x n (p.trans (map_zero _).symm))
  apply b
  apply inj (y - c • x) (sub_ne_zero.mpr (t c))
  rw [map_zero]
  change r.pairedGrid B (y.val - c • x.val) = 0
  rw [map_sub,map_smul]
  exact sub_eq_zero.mpr p

theorem axis {z : V} (k : ∀ B : r.pairSpace,
    vecMulVec r.p z * B.val = vecMulVec r.x z * r.mate B) : z ∈ ray r.y := by
  apply a.total
  intro B
  have h := k B
  rw [vecMulVec_mul,vecMulVec_mul] at h
  have j := congrArg (probe r.q) h
  rw [probe_outer,probe_outer,r.pure.qx,zero_smul] at j
  have m := (smul_eq_zero.mp j).resolve_left r.pure.qp
  rw [m,vecMulVec_zero] at h
  exact r.onPlane_iff.mpr ⟨m,(vecMulVec_eq_zero.mp h.symm).resolve_left r.g.toFrame.left_ne⟩

end Case

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.axis

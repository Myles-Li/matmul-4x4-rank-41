import ExtnBalanced
import CubGeneral

/-! # Uniqueness of the correction by a physical row -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter


def Small (L : Operator) : Prop := ∃ (f : V →ₗ[ℂ] ℂ) (M : Mat4), ∀ x : V, L x = f x • M

theorem Small.dim {L : Operator} (h : Small L) : rk L ≤ 1 := by
  obtain ⟨f,M,e⟩ := h
  apply le_trans _ (line_le M)
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_span_singleton.mpr ⟨_,(e x).symm⟩

theorem small_of_dim {L : Operator} (d : rk L ≤ 1) : Small L := by
  by_cases z : ∀ x, L x = 0
  · exact ⟨0,0,fun x => by simp [z]⟩
  push Not at z
  obtain ⟨x,nx⟩ := z
  obtain ⟨f,nf⟩ := separate nx
  refine ⟨(f (L x))⁻¹ • f.comp L,L x,?_⟩
  intro a
  have t : L a ∈ LinearMap.range L := ⟨_,rfl⟩
  rw [same_line _ d nx] at t
  obtain ⟨k,e⟩ := Submodule.mem_span_singleton.mp t
  rw [LinearMap.smul_apply,LinearMap.comp_apply,← e,map_smul,smul_eq_mul,smul_eq_mul,
    mul_comm k,← mul_assoc,inv_mul_cancel₀ nf,one_mul]

theorem Small.red {L : Operator} (h : Small L) : Extn.Reduced L :=
  h.elim fun f a => a.elim fun M e => rank_one_reduced L f M e

def Adjust (L : Operator) (v : V) := Small (L - colOuter v)

theorem compare {L M : Operator} {u v w : V} {c : ℂ}
    (h : Adjust L u) (k : Adjust M v) (q : Adjust (L+c • M) w) :
    w = u + c • v := by
  obtain ⟨f,_,a⟩ := h
  obtain ⟨g,_,b⟩ := k
  obtain ⟨j,_,d⟩ := q
  obtain ⟨x,hf,hg,hj,nx⟩ := common_zero_three f g j
  specialize a x
  specialize b x
  specialize d x
  rw [hf,zero_smul,LinearMap.sub_apply,sub_eq_zero] at a
  rw [hg,zero_smul,LinearMap.sub_apply,sub_eq_zero] at b
  rw [hj,zero_smul,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,a,b] at d
  change vecMulVec x u + c • vecMulVec x v - vecMulVec x w = 0 at d
  rw [← vecMulVec_smul,← vecMulVec_add,← vecMulVec_sub,vecMulVec_eq_zero] at d
  exact (sub_eq_zero.mp (d.resolve_left nx)).symm

end Rank41.Extra

#print axioms Rank41.Extra.compare
#print axioms Rank41.Extra.small_of_dim

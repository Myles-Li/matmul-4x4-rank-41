import QuintBasis

/-! # The space of centers has dimension at most three -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Independent
variable {h k : V} (a : Independent r s h k)
include a


theorem block_orth : Block r ≤ orthMat (fixedPart r) := by
  intro B m
  apply (orthMat_iff _ _).mpr
  intro M e
  have t := a.silence (Submodule.mem_sup_left (fixed_le r e)) m 1
  rwa [Matrix.one_mul,pairing_swap] at t

theorem split {M : Mat4} (m : M ∈ orthMat (fixedPart r)) :
    ∃ x ∈ center r h k, M - form h k x ∈ Block r := by
  let L := (form h k).coprod (Block r).subtype
  have j : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,B⟩ e
    change form h k x + B.val = 0 at e
    have p := a.unique (show form h k x ∈ Block r by
      rw [eq_neg_of_add_eq_zero_left e];exact (Block r).neg_mem B.property)
    rw [p,map_zero,zero_add] at e
    exact Prod.ext p (Subtype.ext e)
  have onto : Function.Surjective L := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,dimM,LinearMap.finrank_range_of_inj j,finrank_prod,finrank_prod,
      dimV,block_size,a.counts.1]
  obtain ⟨⟨x,B⟩,e⟩ := onto M
  change form h k x + B.val = M at e
  subst M
  exact ⟨x,((orthMat _).add_mem_iff_left (a.block_orth B.property)).mp m,
    by rw [add_sub_cancel_left];exact B.property⟩

theorem size : finrank ℂ (center r h k) + finrank ℂ (fixedPart r) = 8 := by
  let Y := center r h k
  let T := (form h k).domRestrict Y
  have l : LinearMap.range T ⊔ Block r = orthMat (fixedPart r) := by
    refine le_antisymm (sup_le ?_ a.block_orth) ?_
    · rintro _ ⟨x,rfl⟩
      exact x.property
    intro M m
    obtain ⟨x,p,b⟩ := a.split m
    exact Submodule.mem_sup.mpr ⟨_,⟨⟨x,p⟩,rfl⟩,_,b,add_sub_cancel _ _⟩
  have z : LinearMap.range T ⊓ Block r = ⊥ := by
    apply bot_unique
    rintro _ ⟨⟨x,rfl⟩,b⟩
    change form h k x.val = 0
    rw [show x.val = 0 from a.unique b,map_zero]
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    exact Subtype.ext (a.unique (show T x ∈ Block r by rw [e];exact Submodule.zero_mem _))
  have t := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T) (Block r)
  rw [z,finrank_bot,l,LinearMap.finrank_range_of_inj inj,block_size,a.counts.1] at t
  have e := orthMat_dim (fixedPart r)
  unfold Y at t
  omega

theorem bound : finrank ℂ (center r h k) ≤ 3 := by
  have l := a.size
  have t := a.five_tests a.general
  omega

end Independent

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Independent.split
#print axioms Rank41.Radial.Quint.Independent.size
#print axioms Rank41.Radial.Quint.Independent.bound

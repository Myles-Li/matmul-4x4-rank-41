import QuintCapture

/-! # Exactly eight independent second readings at the distinguished group -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Parallel
variable {μ : ℂ} {v : V} (a : Parallel r s μ v)
include a


theorem detected {B : Mat4} (z : ∀ i ∈ r.cohort μ, r.F.right i B = 0) : B ∈ Block r := by
  apply a.captures
  intro C m
  apply (orthMat_iff _ _).mpr
  intro M n
  rw [adjoint,← recover _ r.correct,r.pair_out]
  apply Finset.sum_eq_zero
  intro i _
  rw [send_apply]
  by_cases h : i ∈ r.groupAt μ
  · by_cases j : i ∈ r.I
    · rw [Pencil2.label_off a.front.cov n j,zero_mul,zero_mul]
    rw [z _ (Finset.mem_sdiff.mpr ⟨h,j⟩),mul_zero,zero_mul]
  rw [m i h,mul_zero]

theorem eight :
    (r.cohort μ).card = 8 ∧ ∀ B ∈ Block r, ∀ i ∈ r.cohort μ, r.F.right i B = 0 := by
  let f : Mat4 →ₗ[ℂ] (↥(r.cohort μ) → ℂ) := LinearMap.pi fun i => r.F.right i.val
  have l : LinearMap.ker f ≤ Block r :=
    fun _ e => a.detected (fun i m => congrFun (LinearMap.mem_ker.mp e) ⟨i,m⟩)
  have x := f.finrank_range_add_finrank_ker
  rw [dimM] at x
  have j := (LinearMap.range f).finrank_le
  rw [finrank_pi,Fintype.card_coe] at j
  have d : finrank ℂ (Block r) = 8 := by rw [block_size,a.counts.1]
  have y := Submodule.finrank_mono l
  rw [d] at y
  have g := a.at_most
  have e : LinearMap.ker f = Block r := Submodule.eq_of_le_of_finrank_le l (by rw [d];omega)
  exact ⟨by omega,fun _ h i m => congrFun (LinearMap.mem_ker.mp (e.ge h)) ⟨i,m⟩⟩

theorem additional {I : Finset (Fin 40)} (m : 4 ≤ I.card)
    (d : Disjoint I (r.cohort μ)) :
    2 ≤ finrank ℂ (LinearMap.range
      ((coordinateMap I).comp ((rightData r).domRestrict (Block r)))) := by
  have p : 11 ≤ (I ∪ r.cohort μ).card := by
    rw [Finset.card_union_of_disjoint d,a.eight.1]
    omega
  obtain ⟨U,u,k⟩ := Finset.exists_subset_card_eq p
  have l := project_plane (D := ann r.W) (spin_correct r.correct) (by simp) a.plane U k.ge (by omega)
  rw [ann_ann] at l
  let g : columnsIn r.W →ₗ[ℂ] (↥I → ℂ) :=
    (coordinateMap I).comp ((rightData r).comp (trMat.domRestrict (columnsIn r.W)))
  have h : rk (Rank41.visible (spin r.F) r.W U) ≤ rk g := by
    apply rk_mono
    intro x e
    funext i
    have y : x.val.transpose ∈ Block r := by
      intro v
      rw [vecMul_transpose]
      exact x.property v
    change (spin r.F).right i.val x.val = 0
    rw [← transpose_transpose x.val,spin_right]
    rcases Finset.mem_union.mp (u i.property) with w|w
    · exact congrFun e ⟨i.val,w⟩
    exact a.eight.2 _ y _ w
  apply (l.trans h).trans
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  refine ⟨⟨x.val.transpose,?_⟩,rfl⟩
  intro v
  rw [vecMul_transpose]
  exact x.property v

end Parallel

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Parallel.eight
#print axioms Rank41.Radial.Quint.Parallel.additional

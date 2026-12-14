import QuintSix

/-! # A relation on the distinguished group for every weighted first map -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Parallel
variable {μ : ℂ} {v : V} (a : Parallel r s μ v)
include a


theorem special_kernel :
    7 ≤ finrank ℂ ((firstSlot r) ⊓ LinearMap.ker
      ((coordinateMap (r.cohort μ)).comp (labels r.F)) : Submodule ℂ Mat4) := by
  let D := shadow r.F (r.groupAt μ)
  let f := Rank41.visible (reflect r.F).transpose D (r.groupAt μ)
  have h : rk f ≤ 1 := (r.moving_node a.chosen.smooth a.broad μ).thin r.correct a.columns
  have e := f.finrank_range_add_finrank_ker
  rw [columns_dim,show finrank ℂ D = 2 from a.columns] at e
  have b : 7 ≤ finrank ℂ (LinearMap.ker f) := by unfold rk at h;omega
  rw [← Submodule.finrank_map_subtype_eq (columnsIn D) (LinearMap.ker f)] at b
  apply b.trans
  apply Submodule.finrank_mono
  rintro _ ⟨M,m,rfl⟩
  have z (i : Fin 40) (p : i ∈ r.groupAt μ) : r.F.left i M.val = 0 := by
    have g : r.F.left i M.val.transpose.transpose = 0 :=
      congrFun (LinearMap.mem_ker.mp m) ⟨i,p⟩
    rwa [transpose_transpose] at g
  refine ⟨first_iff.mpr ⟨z _ (r.includes_anchors μ (r.ij_subset (by simp))),
    z _ (r.includes_anchors μ (r.ij_subset (by simp)))⟩,?_⟩
  exact LinearMap.mem_ker.mpr (funext fun i => z _ (Finset.mem_sdiff.mp i.property).1)

theorem special (C : Mat4) :
    ∃ D ≤ orth r (LinearMap.range (weighted r C)), Located D (r.cohort μ) ∧
      1 ≤ finrank ℂ D := by
  let I := r.cohort μ
  let g := (coordinateMap I).comp (labels r.F)
  have d := Twv.balance (firstSlot r) g
  rw [← LinearMap.range_domRestrict,first_dim] at d
  have e : 7 ≤ finrank ℂ (firstSlot r ⊓ LinearMap.ker g : Submodule ℂ Mat4) := a.special_kernel
  let f : (↥I → ℂ) →ₗ[ℂ] (↥I → ℂ) := LinearMap.pi fun i => weight r C i.val • LinearMap.proj i
  have p : LinearMap.range ((coordinateMap I).comp (weighted r C)) ≤
      (LinearMap.range (g.domRestrict (firstSlot r))).map f := by
    rintro _ ⟨x,rfl⟩
    refine ⟨_,⟨x.2 - μ • x.1,rfl⟩,?_⟩
    funext i
    change weight r C i.val * r.F.left i.val (x.2.val - μ • x.1.val) =
      weighted r C x i.val
    rw [weighted_eq,shift_eq,(r.cohort_mem.mp i.property).2,map_sub,map_smul,smul_eq_mul]
  have k := (Submodule.finrank_mono p).trans (Submodule.finrank_map_le _ _)
  obtain ⟨D,l,m,w⟩ := patch (weighted r C) (I := I) (fun _ h => (r.cohort_mem.mp h).1)
  rw [show I.card = 8 from a.eight.1] at w
  unfold rk at w
  have q := (Nat.add_le_add k e).trans d.le
  exact ⟨D,l,m,by omega⟩

end Parallel

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Parallel.special_kernel
#print axioms Rank41.Radial.Quint.Parallel.special

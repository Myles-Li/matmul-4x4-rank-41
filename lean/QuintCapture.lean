import QuintCenter

/-! # The distinguished group captures every second input on two columns -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Parallel
variable {μ : ℂ} {v : V} (a : Parallel r s μ v)
include a


theorem some_zero {B : Mat4}
    (h : ∀ C ∈ r.nodes μ, C * B.transpose ∈ orthMat (firstSlot r)) :
    ∃ C ∈ r.nodes μ, C ≠ 0 ∧ C * B.transpose = 0 := by
  let f := (Twv.post B.transpose).domRestrict (r.nodes μ)
  have p : LinearMap.range f ≤ orthMat (firstSlot r) := by
    rintro _ ⟨C,rfl⟩
    exact h _ C.property
  by_contra! k
  have j : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro C e
    by_contra n
    exact k _ C.property (fun y => n (Subtype.ext y)) e
  have eq : LinearMap.range f = orthMat (firstSlot r) := by
    apply Submodule.eq_of_le_of_finrank_le p
    rw [LinearMap.finrank_range_of_inj j,a.double]
    have d := orthMat_dim (firstSlot r)
    rw [first_dim] at d
    omega
  let D := ann (shadow r.F (r.groupAt μ))
  have cap (X : LabelRead) (m : ∀ M ∈ firstSlot r, X M = 0) : cols (entries X) ≤ D := by
    have y : entries X ∈ orthMat (firstSlot r) :=
      (orthMat_iff _ _).mpr (by rw [pairing_entries]; exact m)
    obtain ⟨C,q⟩ := eq.ge y
    rintro _ ⟨u,rfl⟩
    rw [← q]
    apply ann_iff.mpr
    intro z l
    change (C.val * B.transpose) *ᵥ u ⬝ᵥ z = 0
    rw [dotProduct_comm,← mulVec_mulVec,dotProduct_mulVec,
      show vecMul z C.val = 0 from l _ C.property,zero_dotProduct]
  have w := sup_le (cap r.A (fun _ m => (first_iff.mp m).1))
    (cap r.N (fun _ m => (first_iff.mp m).2))
  rw [a.broad] at w
  have t := ann_dim (shadow r.F (r.groupAt μ))
  change _ + finrank ℂ D = 4 at t
  rw [a.columns,top_unique w,finrank_top,dimV] at t
  contradiction

theorem captures {B : Mat4}
    (u : ∀ C ∈ r.nodes μ, C * B.transpose ∈ orthMat (firstSlot r)) :
    B ∈ Block r := by
  let D := ann r.W
  have row {C : Mat4} (m : C ∈ r.nodes μ) : C ∈ rowsIn D :=
    a.side (Submodule.mem_sup_left (r.node_first m))
  have eq (C : Mat4) (b : V) : B *ᵥ vecMul b C = vecMul b (C * B.transpose) := by
    rw [← vecMul_vecMul,vecMul_transpose]
  obtain ⟨C,m,n,y⟩ := a.some_zero u
  obtain ⟨b,t⟩ : ∃ b : V, vecMul b C ≠ 0 := by
    by_contra! g
    exact n (Matrix.vecMul_injective (funext fun w => (g w).trans (vecMul_zero w).symm))
  have p : D ⊓ LinearMap.ker B.mulVecLin ≠ ⊥ := by
    intro z
    apply t
    exact z.le ⟨row m b,show B *ᵥ vecMul b C = 0 by rw [eq,y,vecMul_zero]⟩
  have low : finrank ℂ (D.map B.mulVecLin) ≤ 1 := by
    have e := Twv.balance D B.mulVecLin
    rw [show finrank ℂ D = 2 from a.plane] at e
    have o := Nat.pos_of_ne_zero (fun g => p (Submodule.finrank_eq_zero.mp g))
    omega
  have zero (A : Mat4) (l : A ∈ r.nodes μ) : A * B.transpose = 0 := by
    have h : rowSpace (A * B.transpose) ≤ D.map B.mulVecLin := by
      rintro _ ⟨x,rfl⟩
      refine ⟨_,row l x,?_⟩
      rw [mulVecLin_apply,mulVecLin_apply,mulVec_transpose,eq]
    apply first_clean a.chosen.eligible (u _ l)
    exact (dimRows _).symm.le.trans ((Submodule.finrank_mono h).trans low)
  have f := a.full_rows (X := D ⊓ LinearMap.ker B.mulVecLin) inf_le_left (by
    intro A l x
    exact ⟨row l x,show B *ᵥ vecMul x A = 0 by rw [eq,zero A l,vecMul_zero]⟩)
  intro x
  rw [← ann_ann r.W]
  exact ann_iff.mpr fun z j => by
    rw [← dotProduct_mulVec,show B *ᵥ z = 0 from (f.ge j).2,dotProduct_zero]

end Parallel

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Parallel.captures

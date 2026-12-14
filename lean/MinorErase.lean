import SupportCaps
import PolesColumn

/-! # Cancelling a full set of second evaluations on a plane -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter

open Pencil Restriction CoefficientRankSum RectangularCompletion
variable {F : Square ℂ (Fin 40)} {D : Submodule ℂ V} {s : Finset (Fin 40)} {z y : V}


def whole (F : Square ℂ (Fin 40)) (s : Finset (Fin 40)) : Mat4 →ₗ[ℂ] (↥s → ℂ) :=
  LinearMap.pi fun i => F.right i

theorem erasure (c : Correct F) (d : finrank ℂ D = 2)
    (hit : LinearMap.range (whole F s) ≤ LinearMap.range (visible F D s)) :
    26 + finrank ℂ (isolated F D s) ≤ sᶜ.card := by
  obtain ⟨L,J,id,off⟩ := matrix_kernel_section D (k := 2) (by rw [d])
  let P : InputPair ℂ 4 2 4 4 := InputPair.ofRetraction L J id
  let W := visible F D s
  obtain ⟨a,ha⟩ := W.rangeRestrict.exists_rightInverse_of_surjective W.range_rangeRestrict
  let R := (whole F s).codRestrict (LinearMap.range W) (fun x => hit ⟨_,rfl⟩)
  let f := a.comp (R.comp P.right)
  have eq (B : Mat ℂ 2 4) : W (f B) = whole F s (P.right B) :=
    congrArg Subtype.val (LinearMap.congr_fun ha (R (P.right B)))
  let Z := P.right - (columnsIn D).subtype.comp f
  let T := isolated F D s
  have sep (v : T) (h : ∀ i, (retain F sᶜ).right i v.val = 0) : v = 0 := by
    apply Subtype.ext
    apply right_separates F c
    intro i
    by_cases hi : i ∈ s
    · exact ((isolated_iff F D s _).mp v.property).2 i hi
    exact h ⟨i,Finset.mem_compl.mpr hi⟩
  obtain ⟨k,G,C,h,g⟩ := substitute_right (retain F sᶜ) P.left Z T.subtype sep
  have ex (A B) : G.eval A B = A * B := by
    rw [g,retain_eval F c]
    · change (A * L) * (J * B - (f B).val + (C B).val) = _
      rw [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_assoc,← Matrix.mul_assoc L,id,Matrix.one_mul,
        Matrix.mul_assoc,annihilate_columns D L off _ (f B).property,Matrix.mul_zero,
        Matrix.mul_assoc,annihilate_columns D L off _ ((isolated_iff _ _ _ _).mp (C B).property).1,
        Matrix.mul_zero,sub_zero,add_zero]
    intro i hi
    have m := Finset.notMem_compl.mp hi
    have u : F.right i (f B).val = F.right i (P.right B) := congrFun (eq B) ⟨i,m⟩
    right
    change F.right i (P.right B - (f B).val + (C B).val) = 0
    rw [map_add,map_sub,u,sub_self,zero_add]
    exact ((isolated_iff _ _ _ _).mp (C B).property).2 i m
  rw [Fintype.card_coe] at h
  exact (Nat.add_le_add_right (min_two k G ex) _).trans h.le

end Rank41.Minor

#print axioms Rank41.Minor.erasure

import PencilLine
import NodeTests

/-! # Simultaneously undetected first matrices and supported tests -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

open Pencil Radial
open scoped Classical

variable {n : ℕ} {G : Square ℂ (Fin n)} {s : Finset (Fin n)}

def Blank (G : Square ℂ (Fin n)) (s : Finset (Fin n)) (M : Mat4) :=
  ∀ i ∈ s, G.left i M = 0

theorem blank_kills (h : Correct G) {M C : Mat4} (z : Blank G s M)
    (c : C ∈ testsOn G s) : M.transpose * C = 0 := by
  have k (B : Mat4) : pairing B (M.transpose * C) = 0 := by
    rw [← pairing_shift,← recover G h]
    change pairing C (∑ i, (send G M B i) • G.output i) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,smul_eq_mul,send_apply,pairing_swap]
    by_cases e : i ∈ s
    · rw [z i e,zero_mul,zero_mul]
    rw [c i e,mul_zero]
  ext i j
  simpa [pairing_swap (Matrix.single i j _)] using k (Matrix.single i j 1)

def shadow (G : Square ℂ (Fin n)) (s : Finset (Fin n)) : Submodule ℂ V where
  carrier := {v | ∀ C ∈ testsOn G s, vecMul v C = 0}
  zero_mem' := by intro C _; rw [zero_vecMul]
  add_mem' := fun x y C h => by rw [add_vecMul,x C h,y C h,add_zero]
  smul_mem' := fun c _ x C h => by rw [smul_vecMul,x C h,smul_zero]

theorem blank_shadow (h : Correct G) {u w : V} (z : Blank G s (vecMulVec u w)) (nw : w ≠ 0) :
    u ∈ shadow G s := by
  intro C c
  have t := blank_kills h z c
  rw [← show trMat (vecMulVec u w) = (vecMulVec u w).transpose from rfl,
    tr_outer,vecMulVec_mul,vecMulVec_eq_zero] at t
  exact t.resolve_left nw

theorem mask_zero (G : Square ℂ (Fin n)) (s : Finset (Fin n)) (u w : V) :
    maskRows G (↑s : Set (Fin n)) w u = 0 ↔ Blank G s (vecMulVec u w) := by
  constructor
  · intro k i hi
    simpa [maskRows,hi] using congrFun k i
  intro b
  funext i
  by_cases e : i ∈ s
  · simp [maskRows,e,b i e]
  simp [maskRows,e]

theorem shadow_motion (h : Correct G) {u y : V} (hy : y ≠ 0) (sm : Smooth G y)
    (z : Blank G s (vecMulVec u y)) (w : V) :
    maskRows G (↑s : Set (Fin n)) w u ∈
      LinearMap.range ((maskRows G (↑s : Set (Fin n)) y).domRestrict (shadow G s)) := by
  obtain ⟨d,p⟩ := sm.motion u w
  have b : Blank G s (vecMulVec d y - vecMulVec u w) := by
    intro i hi
    rw [map_sub,p i (z i hi),sub_self]
  have m : d ∈ shadow G s := by
    intro C hC
    have k := blank_kills h b hC
    rw [transpose_sub,transpose_vecMulVec,transpose_vecMulVec,Matrix.sub_mul,
      vecMulVec_mul,vecMulVec_mul,blank_shadow h z hy C hC,vecMulVec_zero,sub_zero,
      vecMulVec_eq_zero] at k
    exact k.resolve_left hy
  refine ⟨⟨d,m⟩,?_⟩
  change maskRows G (↑s : Set (Fin n)) y d = _
  funext i
  by_cases hi : i ∈ s
  · simp [maskRows,hi,p i (z i hi)]
  simp [maskRows,hi]

end Rank41.Restriction

#print axioms Rank41.Restriction.blank_kills
#print axioms Rank41.Restriction.shadow_motion

import BlockRestriction
import CoefficientRankSum

/-!
# An affine chart of a two-read incidence
A first read of rank at least two admits a second read for which the two
equations can be solved in the first factor. The choice below only uses
the rank sum, separation and elementary linear algebra.
-/

noncomputable section
namespace Rank41
open Module Matrix RectangularCompletion CoefficientRankSum

abbrev V4 (K : Type*) := Fin 4 → K
abbrev M4 (K : Type*) := Mat K 4 4
variable {K : Type*} [Field K]

abbrev Read4 (K : Type*) [Field K] := M4 K →ₗ[K] K

def colOuter (y : V4 K) : V4 K →ₗ[K] M4 K where
  toFun x := vecMulVec x y
  map_add' x z := add_vecMulVec x z y
  map_smul' c x := smul_vecMulVec c x y

def rowOuter (x : V4 K) : V4 K →ₗ[K] M4 K where
  toFun y := vecMulVec x y
  map_add' y z := vecMulVec_add x y z
  map_smul' c y := vecMulVec_smul c x y

def atRow (y : V4 K) : M4 K →ₗ[K] V4 K where
  toFun M := vecMul y M
  map_add' M N := vecMul_add M N y
  map_smul' c M := vecMul_smul y c M

def evalCol (A : Read4 K) (y : V4 K) := A.comp (colOuter y)
def evalRow (A : Read4 K) (x : V4 K) := A.comp (rowOuter x)

@[simp] theorem evalCol_apply (A : Read4 K) (x y : V4 K) :
    evalCol A y x = A (vecMulVec x y) := rfl

@[simp] theorem evalRow_apply (A : Read4 K) (x y : V4 K) :
    evalRow A x y = A (vecMulVec x y) := rfl

@[simp] theorem atRow_apply (y : V4 K) (M : M4 K) : atRow y M = vecMul y M := rfl
@[simp] theorem colOuter_apply (x y : V4 K) : colOuter y x = vecMulVec x y := rfl
@[simp] theorem rowOuter_apply (x y : V4 K) : rowOuter x y = vecMulVec x y := rfl

theorem unit_outer (i j : Fin 4) :
    vecMulVec (Pi.single i (1 : K)) (Pi.single j 1) = Matrix.single i j 1 := by
  ext a b
  by_cases h : a = i <;> by_cases k : b = j <;>
    simp [vecMulVec_apply,Matrix.single_apply,h,k] <;> grind

theorem common_zero_three (f g h : V4 K →ₗ[K] K) :
    ∃ u, f u = 0 ∧ g u = 0 ∧ h u = 0 ∧ u ≠ 0 := by
  let L := f.prod (g.prod h)
  have hn : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by simp [V4,finrank_prod])
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  change (f u, g u, h u) = (0, (0, 0)) at hu
  simp only [Prod.mk.injEq] at hu
  exact ⟨u,hu.1,hu.2.1,hu.2.2,hne⟩

theorem normalized_dot {y : V4 K} (hy : y ≠ 0) : ∃ d, y ⬝ᵥ d = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  change y i ≠ 0 at hi
  exact ⟨Pi.single i (y i)⁻¹, by rw [dotProduct_single, mul_inv_cancel₀ hi]⟩

theorem detect_row {B : M4 K} (hn : B ≠ 0) : ∃ y, vecMul y B ≠ 0 := by
  by_contra! h
  apply hn
  ext i j
  have e := congrFun (h (Pi.single i 1)) j
  simpa [single_vecMul] using e

/-- At a point of the incidence, the chosen columns d,e give an identity minor. -/
structure Frame (A N : Read4 K) (x y d e b : V4 K) : Prop where
  ax : A (vecMulVec x y) = 0
  nx : N (vecMulVec x y) = 0
  ad : A (vecMulVec d y) = 1
  nd : N (vecMulVec d y) = 0
  ae : A (vecMulVec e y) = 0
  ne : N (vecMulVec e y) = 1
  step : A (vecMulVec x b) ≠ 0

namespace Frame
variable {A N : Read4 K} {x y d e b : V4 K}

theorem left_ne (h : Frame A N x y d e b) : x ≠ 0 := by
  rintro rfl
  exact h.step (by simp)

theorem right_ne (h : Frame A N x y d e b) : y ≠ 0 := by
  rintro rfl
  simpa using h.ad

theorem distinct (h : Frame A N x y d e b) : A ≠ N := by
  rintro rfl
  exact one_ne_zero (h.ad.symm.trans h.nd)

end Frame

variable {ι : Type*} [Fintype ι]

theorem high_read (F : Square K ι) (h : Correct F) (hr : Fintype.card ι < 64) :
    ∃ i, 1 < (first F i).rank := by
  have s : 64 ≤ ∑ i, (first F i).rank := (all_rank_sums F h).1
  by_contra! q
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => q i)
  simp at a
  omega

omit [Fintype ι] in
theorem rank_two_pivot (F : Square K ι) (i : ι) (hi : 1 < (first F i).rank) :
    ∃ d x y b, F.left i (vecMulVec d y) = 1 ∧
    F.left i (vecMulVec x y) = 0 ∧ F.left i (vecMulVec x b) ≠ 0 := by
  let A := F.left i
  obtain ⟨h,j,v⟩ : ∃ h j, first F i h j ≠ 0 := by
    by_contra! z
    have eq : first F i = 0 := by ext a b; exact z a b
    simp [eq] at hi
  let y : V4 K := Pi.single j 1
  let d : V4 K := (first F i h j)⁻¹ • Pi.single h 1
  have hd : A (vecMulVec d y) = 1 := by
    rw [show vecMulVec d y = (first F i h j)⁻¹ • Matrix.single h j 1 by
          rw [← unit_outer, ← smul_vecMulVec],map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ v
  by_contra! hno
  let l : V4 K := fun a => A (vecMulVec (Pi.single a 1) y)
  let r : V4 K := fun b => A (vecMulVec d (Pi.single b 1))
  have prod : first F i = vecMulVec l r := by
    ext a b
    let u : V4 K := Pi.single a 1
    have hu : A (vecMulVec (u - l a • d) y) = 0 := by
      change evalCol A y (u - l a • d) = 0
      rw [map_sub,map_smul,evalCol_apply,evalCol_apply,hd,smul_eq_mul,mul_one]
      exact sub_self _
    have hv := hno d (u - l a • d) y (Pi.single b 1) hd hu
    change evalCol A (Pi.single b 1) (u - l a • d) = 0 at hv
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hv
    unfold first
    rw [← unit_outer]
    exact hv
  exact (not_lt_of_ge (prod ▸ Matrix.rank_vecMulVec_le l r)) hi

/-- Pick a second actual label. A common zero of two evaluations of A
is available in dimension four. Separation provides the other read. -/
theorem choose_frame (F : Square K ι) (h : Correct F) (hr : Fintype.card ι < 64) :
    ∃ i j x y d e b, Frame (F.left i) (F.left j) x y d e b := by
  obtain ⟨i,hi⟩ := high_read F h hr
  obtain ⟨d,x,y,b,hd,hx,hb⟩ := rank_two_pivot F i hi
  have hy : y ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨u,uy,ub,_,hu⟩ := common_zero_three
    (evalCol (F.left i) y) (evalCol (F.left i) b) 0
  obtain ⟨j,hj⟩ : ∃ j, F.left j (vecMulVec u y) ≠ 0 := by
    by_contra! hno
    exact vecMulVec_ne_zero hu hy (left_separates F h _ hno)
  let e := (F.left j (vecMulVec u y))⁻¹ • u
  have ey : evalCol (F.left i) y e = 0 := by simp only [e,map_smul,uy,smul_zero]
  have eb : evalCol (F.left i) b e = 0 := by simp only [e,map_smul,ub,smul_zero]
  have nj : evalCol (F.left j) y e = 1 := by simp [e,hj]
  let fix := fun t => t - evalCol (F.left j) y t • e
  have z (t) : F.left j (vecMulVec (fix t) y) = 0 := by
    change evalCol (F.left j) y (fix t) = 0
    simp only [fix,map_sub,map_smul,nj,smul_eq_mul,mul_one,sub_self]
  have f (t q) (hq : evalCol (F.left i) q e = 0) :
      F.left i (vecMulVec (fix t) q) = F.left i (vecMulVec t q) := by
    change evalCol (F.left i) q (fix t) = evalCol (F.left i) q t
    simp only [fix,map_sub,map_smul,hq,smul_zero,sub_zero]
  exact ⟨i,j,fix x,y,fix d,e,b,(f x y ey).trans hx,z x,
    (f d y ey).trans hd,z d,ey,nj,(f x b eb) ▸ hb⟩

end Rank41

#print axioms Rank41.choose_frame

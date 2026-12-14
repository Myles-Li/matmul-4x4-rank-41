import ProductCoordinates

/-! # Recovery from four compatible column frames -/
namespace ZeroFrames
open OMA.S_aist_rank_4x4_matrix_multiplication_char0
open Rank47R1

abbrev I := Fin 4
abbrev J := I × I
abbrev R := Fin 47
abbrev Left := R → I → I → ℚ
abbrev Col := R → I → ℚ

def eval (u : Left) (P : Matrix J R ℚ) (b : Col) (p : J) (i j k : I) : ℚ :=
  ∑ r : R, P p r * (u r i j * b r k)

def compatible (u : Left) (P : Matrix J R ℚ) (b : Col) : Prop :=
  ∀ p i j k, eval u P b p i j k =
    if j = k then eval u P b p i 0 0 else 0

def out (u : Left) (P : Matrix J R ℚ) (B : I → Col) : Matrix J J ℚ :=
  Matrix.of fun p q => eval u P (B q.2) p q.1 0 0

def Criterion : Prop :=
  ∃ (u : Left) (P : Matrix J R ℚ) (B : I → Col),
    (∀ l, compatible u P (B l)) ∧ (out u P B).det ≠ 0

theorem forward : H2 → Criterion := by
  rintro ⟨u,v,w,h⟩
  let P : Matrix J R ℚ := Matrix.of fun p r => w r p.2 p.1
  let B : I → Col := fun l r k => v r k l
  have e (p : J) (i j k l : I) :
      eval u P (B l) p i j k =
        if j = k ∧ l = p.2 ∧ p.1 = i then 1 else 0 := by
    simpa only [eval,P,B,Matrix.of_apply,mul_comm, mul_left_comm,mul_assoc] using
      h i j k l p.2 p.1
  refine ⟨u,P,B,?_,?_⟩
  · intro l p i j k
    by_cases hj : j = k <;> simp [e,hj]
  · have ho : out u P B = 1 := by
      ext ⟨a,b⟩ ⟨i,l⟩
      simp [out,e,Matrix.one_apply,eq_comm (a := l),and_comm]
    simp [ho]

theorem backward : Criterion → H2 := by
  rintro ⟨u,P,B,h,hdet⟩
  let D := out u P B
  have left : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨u,fun r k l => B l r k,fun r e f => (D⁻¹ * P) (f,e) r,?_⟩
  intro i j k l e f
  let x : R → ℚ := fun r => u r i j * B l r k
  have z : (P.mulVec x) = fun p => if j = k then D p (i,l) else 0 := by
    funext p
    exact h l p i j k
  change (∑ r, x r * (D⁻¹ * P) (f,e) r) = _
  calc
    _ = ((D⁻¹ * P).mulVec x) (f,e) := by
      simp only [Matrix.mulVec,dotProduct,mul_comm]
    _ = ((D⁻¹).mulVec (P.mulVec x)) (f,e) := by rw [Matrix.mulVec_mulVec]
    _ = _ := by
      rw [z]
      by_cases hj : j = k
      · simp only [hj, if_true]
        change (D⁻¹ * D) (f,e) (i,l) = _
        rw [left]
        simp [Matrix.one_apply,eq_comm (a := l),and_comm]
      · simp [hj,Matrix.mulVec,dotProduct]

theorem exact_criterion : HasRankDecomposition 47 ↔ Criterion :=
  Rank47R1.iffH2.trans ⟨forward,backward⟩

theorem negative : (¬ HasRankDecomposition 47) ↔ ¬ Criterion :=
  not_congr exact_criterion

end ZeroFrames
#print axioms ZeroFrames.exact_criterion
#print axioms ZeroFrames.negative

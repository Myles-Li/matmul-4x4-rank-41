import AnchorCriterion
import RationalFormulaBridge

/-! # The rational coefficient equations

The matrix unit equations are the criterion of the catalogue's R1
reduction. Both implications are proved here from the definition. -/
namespace Rank47R1
open OMA.S_aist_rank_4x4_matrix_multiplication_char0
open RationalFormulaBridge
abbrev I := Fin 4

def H2 : Prop :=
  ∃ u v w : Fin 47 → I → I → ℚ, ∀ a b c d e f : I,
    (∑ r : Fin 47, u r a b * v r c d * w r e f) =
      if b = c ∧ d = e ∧ f = a then 1 else 0

def unit (a b : I) : Matrix I I ℚ :=
  Matrix.of fun i j => if i = a then (if j = b then 1 else 0) else 0

theorem evalUnit (u : I → I → ℚ) (a b : I) :
    (∑ p : I × I, u p.1 p.2 * unit a b p.1 p.2) = u a b := by
  simp [Fintype.sum_prod_type, unit, mul_ite]

theorem unitProduct (a b c d e f : I) :
    (unit a b * unit c d) f e = if b = c ∧ d = e ∧ f = a then 1 else 0 := by
  by_cases hb : b = c <;> by_cases hd : d = e <;> by_cases hf : f = a <;>
    simp [Matrix.mul_apply, unit, mul_ite, hb, hd, hf, eq_comm (a := e) (b := d)]
  grind

theorem toH2 : HasRankDecomposition 47 → H2 := by
  rintro ⟨u,v,w,h⟩
  refine ⟨u,v,fun r i j => w r j i,?_⟩
  intro a b c d e f
  have z := h (unit a b) (unit c d) f e
  simp only [unitProduct, evalUnit] at z
  simpa only [mul_assoc, mul_left_comm, mul_comm] using z.symm


theorem fromH2 : H2 → HasRankDecomposition 47 := by
  rintro ⟨u,v,w,h⟩
  refine ⟨u,v,fun r i j => w r j i,?_⟩
  intro X Y f e
  have lin (A B : Matrix I I ℚ) :
      (A * B) f e = ∑ r : Fin 47, w r e f * (read (u r) A * read (v r) B) := by
    induction A using Matrix.induction_on with
    | h_add A C hA hC =>
      simp only [Matrix.add_apply,hA,hC,map_add,add_mul,mul_add,Finset.sum_add_distrib]
    | h_std_basis i j a =>
      induction B using Matrix.induction_on with
      | h_add B D hB hD =>
        simp only [Matrix.add_apply,hB,hD,map_add,mul_add,Finset.sum_add_distrib]
      | h_std_basis k l b =>
        have single (a : ℚ) (i j : I) : Matrix.single i j a = a • unit i j := by
          ext s t
          simp [Matrix.single_apply,unit,ite_and,eq_comm]
        rw [single a,single b,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,
          Matrix.smul_apply,unitProduct,← h]
        simp only [map_smul,read_apply,evalUnit,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
  simpa only [read_apply,mul_assoc,mul_left_comm,mul_comm] using lin X Y

theorem iffH2 : HasRankDecomposition 47 ↔ H2 := ⟨toH2,fromH2⟩

theorem iffAnchors : H2 ↔ Rank47Anchors.Criterion :=
  iffH2.symm.trans Rank47Anchors.exact_criterion

theorem negative : (¬ H2) ↔ ¬ HasRankDecomposition 47 :=
  not_congr iffH2.symm

end Rank47R1
#print axioms Rank47R1.fromH2
#print axioms Rank47R1.toH2
#print axioms Rank47R1.iffH2
#print axioms Rank47R1.iffAnchors
#print axioms Rank47R1.negative

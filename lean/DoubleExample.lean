import DoubleComplex

/-! # A system with independent skew relations -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


open MvPolynomial

def squareLine := letter (fun _ => 1) * letter (fun _ => 1)

theorem square_mem : squareLine ∈ forms 2 := mul_forms (letter_mem _) (letter_mem _)

def exampleData : Equations :=
  ⟨(MvPolynomial.X 0,0),(0,MvPolynomial.X 1),(squareLine,0),(0,squareLine),
    ⟨isHomogeneous_X _ _,(forms 1).zero_mem⟩,⟨(forms 1).zero_mem,isHomogeneous_X _ _⟩,
    ⟨square_mem,(forms 2).zero_mem⟩,⟨(forms 2).zero_mem,square_mem⟩⟩

theorem last_zero {u : Ring4} (m : u ∈ forms 1) (b c : Ring4)
    (h : u * squareLine = b * MvPolynomial.X 0) (k : u * squareLine = c * MvPolynomial.X 1) : u = 0 := by
  obtain ⟨a,rfl⟩ := letter_bij.ge m
  suffices z : a = 0 by rw [z,map_zero]
  funext i
  let x : V := Pi.single i 1
  have f : eval x (letter a * squareLine) = 0 := by
    by_cases j : (0 : Fin 4) = i
    · subst i
      rw [k,map_mul,eval_X]
      simp [x]
    rw [h,map_mul,eval_X]
    simp [x,j]
  simpa [x,squareLine,letter_eval] using f

theorem example_inj : Function.Injective exampleData.relationsPair := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  have m : exampleData.leftWeave x = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
  have n : exampleData.rightWeave x = 0 := congrArg Prod.fst h
  have a : weave (MvPolynomial.X 0) 0 squareLine 0 x = 0 := congrArg Subtype.val m
  have b : weave 0 (MvPolynomial.X 1) 0 squareLine x = 0 := congrArg Subtype.val n
  simp only [weave,LinearMap.coe_mk,AddHom.coe_mk,mul_zero,zero_add,add_zero,zero_sub,
    neg_eq_zero,sub_zero,Prod.mk_eq_zero] at a b
  have z := last_zero x.2.2.2.property (-x.2.1.val.2) x.2.2.1.val.1
    (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left a.2.2) (sub_eq_zero.mp b.2.1)
  have l : (MvPolynomial.X 0 : Ring4) ≠ 0 := X_ne_zero _
  have j : (MvPolynomial.X 1 : Ring4) ≠ 0 := X_ne_zero _
  have i := (mul_eq_zero.mp a.2.1).resolve_right l
  have o := (mul_eq_zero.mp b.2.2).resolve_right j
  rw [z,zero_mul,zero_add] at a
  rw [z,zero_mul,zero_sub,neg_eq_zero] at b
  have u := (mul_eq_zero.mp a.2.2).resolve_right l
  have v := (mul_eq_zero.mp b.2.1).resolve_right j
  have e := b.1.1
  rw [u,zero_mul,add_zero] at e
  exact Prod.ext (Subtype.ext ((mul_eq_zero.mp e).resolve_right j))
    (Prod.ext (Subtype.ext (Prod.ext i u))
      (Prod.ext (Subtype.ext (Prod.ext v o)) (Subtype.ext z)))

end Rank41.Ten

#print axioms Rank41.Ten.example_inj

import TenDimensions

/-! # Pointwise dependence of two pairs of linear forms -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


open MvPolynomial

theorem letter_inj : Function.Injective letter := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a e
  apply dot_tests
  intro x
  rw [dotProduct_comm,← letter_eval,e,map_zero]

theorem minor_zero_left {a b c d : V} (u : a ≠ 0)
    (k : minor (lineForms (a,b)).val (lineForms (c,d)).val = 0)
    (i : ∀ z : ℂ, lineForms (c,d) ≠ z • lineForms (a,b)) :
    ∃ z : ℂ, b = z • a ∧ d = z • c := by
  change letter a * letter d - letter b * letter c = 0 at k
  have h : Full (dotLeft a) (dotLeft c) := by
    by_contra n
    obtain ⟨x,m⟩ := normalized_dot u
    have z : c = (c ⬝ᵥ x) • a := by
      apply sub_eq_zero.mp
      apply dot_tests
      intro y
      have l : a ⬝ᵥ x * (c ⬝ᵥ y) - a ⬝ᵥ y * (c ⬝ᵥ x) = 0 :=
        Classical.byContradiction fun b => n (full_of_minor (d := x) (e := y) b)
      rw [m,one_mul,mul_comm (a ⬝ᵥ y)] at l
      rw [dotProduct_comm,sub_dotProduct,smul_dotProduct,smul_eq_mul]
      exact l
    have j : d = (c ⬝ᵥ x) • b := by
      apply letter_inj
      apply mul_left_cancel₀ (show letter a ≠ 0 from fun q =>
        u (letter_inj (q.trans (map_zero _).symm)))
      rw [sub_eq_zero.mp k,show letter c = (c ⬝ᵥ x) • letter a from
        (congrArg letter z).trans (map_smul _ _ _),map_smul,
        mul_smul_comm,mul_smul_comm,mul_comm (letter b)]
    exact i _ ((congrArg lineForms (show (c,d) = (c ⬝ᵥ x) • (a,b) from Prod.ext z j)).trans
      (map_smul _ _ _))
  obtain ⟨z,m⟩ := Radial.dependent_forms _ _ (dotLeft b) (dotLeft d) h (by
    intro x
    have q := congrArg (eval x) k
    rw [map_sub,map_mul,map_mul,letter_eval,letter_eval,letter_eval,letter_eval,map_zero,
      mul_comm (b ⬝ᵥ x)] at q
    exact q)
  refine ⟨z,?_,?_⟩
  · apply sub_eq_zero.mp
    apply dot_tests
    intro x
    rw [dotProduct_comm,sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero]
    exact (m x).1
  apply sub_eq_zero.mp
  apply dot_tests
  intro x
  rw [dotProduct_comm,sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero]
  exact (m x).2

end Rank41.Ten

#print axioms Rank41.Ten.minor_zero_left

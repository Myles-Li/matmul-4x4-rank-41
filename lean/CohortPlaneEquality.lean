import CohortPlaneCompare

/-! # The equality case for three spanning planes -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


variable {F : Square ℂ (Fin 40)} {s : Finset (Fin 40)} {D E U : Submodule ℂ V}
  {z : V}

theorem Heavy.proper_sum (b : Budget F s) (h : Correct F)
    (p : Heavy F s D) (q : Heavy F s E) : D ⊔ E ≠ ⊤ := by
  intro e
  have t := Submodule.finrank_sup_add_finrank_inf_eq D E
  rw [e,finrank_top,dimV,show finrank ℂ D = 2 from p.plane,
    show finrank ℂ E = 2 from q.plane] at t
  have k := positive_sub (Plane.meet_ne (p.meet b h q))
  omega

theorem Heavy.common (b : Budget F s) (h : Correct F)
    (p : Heavy F s D) (q : Heavy F s E) (u : Heavy F s U)
    (e : D ⊔ E ⊔ U = ⊤) : D ⊓ E ≤ U := by
  have a : ¬ U ≤ D ⊔ E := fun l => p.proper_sum b h q ((sup_eq_left.mpr l).symm.trans e)
  have x := (Plane.meet_outside u.plane a (u.meet b h p) le_sup_left).1
  have y := (Plane.meet_outside u.plane a (u.meet b h q) le_sup_right).1
  have w : U ⊓ D ≤ D ⊓ E := le_inf inf_le_right ((x.trans y.symm).le.trans inf_le_right)
  have n : D ≠ E := fun l => q.proper_sum b h u (by rw [l,sup_idem] at e;exact e)
  have j := Plane.meet_line p.plane q.plane n (p.meet b h q)
  exact (j.unique w (Plane.meet_ne (u.meet b h p))).ge.trans inf_le_left

theorem Heavy.equality (b : Budget F s) (h : Correct F)
    (p : Heavy F s D) (q : Heavy F s E) (u : Heavy F s U)
    (e : D ⊔ E ⊔ U = ⊤) (a : z ∈ D) (c : z ∈ E) (n : z ≠ 0) :
    imageOn (remainingAt F s z) U = carrier (shared F s D E) ∧
    finrank ℂ (imageOn (remainingAt F s z) U) = 2 ∧ 6 ≤ finrank ℂ (remainingAt F s z) := by
  have v : D ≠ E := fun l => q.proper_sum b h u (by rw [l,sup_idem] at e;exact e)
  have t := Plane.meet_three p.plane q.plane v (p.meet b h q)
  have f := shared_dim (F := F) (s := s) t
  have l := shared_le (F := F) (s := s) a e
  have j := Submodule.finrank_mono l
  have r := (b.limit h n (W := remainingAt F s z) inf_le_left inf_le_right).1
  have k := u.view (p.common b h q u e ⟨a,c⟩) n
  have m := Submodule.finrank_mono (sup_le (quiet_le F s a) (quiet_le F s c))
  have x := Submodule.finrank_sup_add_finrank_inf_eq (quiet F s D) (quiet F s E)
  have y := p.four
  have w := q.four
  have arith := (show ∀ i j k m t a b : ℕ, i ≤ j → j ≤ k → m ≤ 6 → k+4 ≤ m →
      t ≤ m → t+i=a+b → 4 ≤ a → 4 ≤ b → k ≤ j ∧ k = 2 ∧ 6 ≤ m by intros;omega)
    _ _ _ _ _ _ _ f j r k m x y w
  exact ⟨(Submodule.eq_of_le_of_finrank_le l arith.1).symm,arith.2⟩

end Rank41.Ten

#print axioms Rank41.Ten.Heavy.common
#print axioms Rank41.Ten.Heavy.equality

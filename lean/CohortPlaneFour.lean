import CohortPlaneEquality

/-! # Exclusion of four planes with every triple spanning -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


variable {F : Square ℂ (Fin 40)} {s : Finset (Fin 40)}
  {D E U W : Submodule ℂ V}

theorem Budget.no_four (b : Budget F s) (h : Correct F)
    (p : Heavy F s D) (q : Heavy F s E) (u : Heavy F s U) (w : Heavy F s W)
    (e : D ⊔ E ⊔ U = ⊤) (f : D ⊔ E ⊔ W = ⊤)
    (g : D ⊔ U ⊔ W = ⊤) (j : E ⊔ U ⊔ W = ⊤) : False := by
  obtain ⟨z,k,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Plane.meet_ne (p.meet b h q))
  have l : z ∈ U := p.common b h q u e k
  let A := remainingAt F s z
  let B := imageOn A W
  have x := p.equality b h q w f k.1 k.2 n
  have a : imageOn A U = B := (p.equality b h q u e k.1 k.2 n).1.trans x.1.symm
  have c : imageOn A E = B := (p.equality b h u q (by rwa [sup_right_comm]) k.1 l n).1.trans
    (p.equality b h u w g k.1 l n).1.symm
  have d : imageOn A D = B := (q.equality b h u p
    (by rw [sup_right_comm,sup_comm E D];exact e) k.2 l n).1.trans
    (q.equality b h u w j k.2 l n).1.symm
  apply (b.limit h n (W := A) inf_le_left inf_le_right).2 x.2.2 B x.2.1
  intro M r v
  have y : D ⊔ E ⊔ U ≤ B.comap M.mulVecLin := by
    refine sup_le (sup_le ?_ ?_) ?_
    · exact fun _ t => d.le (image_mem r t)
    · exact fun _ t => c.le (image_mem r t)
    exact fun _ t => a.le (image_mem r t)
  exact y (e.ge Submodule.mem_top)

end Rank41.Ten

#print axioms Rank41.Ten.Budget.no_four

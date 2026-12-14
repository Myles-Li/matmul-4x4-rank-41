import CohortPlaneCrop

/-! # A six-dimensional limit with an exclusion at equality -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


variable {F : Square ℂ (Fin 40)} {s : Finset (Fin 40)}

theorem tr_dimension (W : Submodule ℂ Mat4) : finrank ℂ (W.map trMat) = finrank ℂ W := by
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
    (show Function.Injective (trMat.domRestrict W) from
      fun _ _ p => Subtype.ext (transpose_injective p))]

theorem Budget.limit (b : Budget F s) (h : Correct F) {z : V} (n : z ≠ 0)
    {W : Submodule ℂ Mat4} (k : W ≤ firstZero F s) (l : W ≤ LinearMap.ker (atCol z)) :
    finrank ℂ W ≤ 6 ∧ (6 ≤ finrank ℂ W →
      ∀ D : Submodule ℂ V, finrank ℂ D = 2 → ¬ W ≤ columnsIn D) := by
  obtain ⟨a,G,m,e,c⟩ := b.crop h n
  have t := transpose_in k l
  have u : CorrectOn G (W.map trMat) := fun M p => c M (t p)
  rw [← tr_dimension W]
  constructor
  · by_contra! v
    have i := seven_cost u (perp_dim n) (t.trans (iso_le _ _ _)) v
    rw [Fintype.card_fin] at i
    omega
  intro v D d w
  have p : (W.map trMat).map trMat ≤ columnsIn D := by
    rintro _ ⟨_,⟨M,r,rfl⟩,rfl⟩
    change M.transpose.transpose ∈ _
    rw [transpose_transpose]
    exact w r
  have i := row_plane_cost (transpose_correct h) e u d p v
  rw [Fintype.card_fin] at i
  omega

theorem Budget.ten (b : Budget F s) (h : Correct F) : finrank ℂ (firstZero F s) ≤ 10 := by
  obtain ⟨z,n⟩ := exists_ne (0 : V)
  have p := (b.limit h n (W := firstZero F s ⊓ LinearMap.ker (atCol z))
    inf_le_left inf_le_right).1
  have q := balance (firstZero F s) (atCol z)
  have k := ((firstZero F s).map (atCol z)).finrank_le
  rw [dimV] at k
  exact (show ∀ i j l : ℕ, j≤6 → i+j=l → i≤4 → l≤10 by intros;omega) _ _ _ p q k

end Rank41.Ten

#print axioms Rank41.Ten.Budget.limit
#print axioms Rank41.Ten.Budget.ten

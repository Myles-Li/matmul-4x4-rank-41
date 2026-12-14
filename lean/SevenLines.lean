import SevenNoTangent

/-! # Rank-one operators whose pairwise sums have rank at most one -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv


variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {S U : Submodule ℂ A}

theorem line_comparison (a : finrank ℂ S ≤ 1) {x : A}
    (p : x ∈ S) (n : x ≠ 0) (q : x ∈ U) : S ≤ U := by
  have h : S ⊓ U ≠ ⊥ := by
    intro e
    have g : x ∈ S ⊓ U := ⟨p,q⟩
    rw [e,Submodule.mem_bot] at g
    exact n g
  exact (Submodule.eq_of_le_of_finrank_le
    (show S ⊓ U ≤ S from inf_le_left) (a.trans (positive_sub h))).symm.le.trans inf_le_right

theorem add_line {D E : End ℂ A}
    (b : finrank ℂ (S.map (D+E)) ≤ 1)
    {h : A} (p : h ∈ S) (d : D h = 0) (n : E h ≠ 0) : S.map D ≤ S.map E := by
  have k : E h ∈ S.map (D+E) := ⟨h,p,by rw [LinearMap.add_apply,d,zero_add]⟩
  have l := line_comparison b k n (show E h ∈ S.map E from ⟨_,p,rfl⟩)
  rintro _ ⟨g,q,rfl⟩
  have t : D g + E g ∈ S.map E := l ⟨g,q,rfl⟩
  simpa using (S.map E).sub_mem t (show E g ∈ S.map E from ⟨_,q,rfl⟩)

theorem common_image {D : Fin 4 → End ℂ A}
    (s : ∀ i, finrank ℂ (S.map (D i)) ≤ 1)
    (u : ∀ i j, finrank ℂ (S.map (D i + D j)) ≤ 1)
    {i j : Fin 4} {g h : A} (a : g ∈ S) (n : D i g ≠ 0)
    (p : h ∈ S) (l : D i h = 0) (q : D j h ≠ 0) :
    ∀ k, S.map (D k) ≤ S.map (D i) := by
  have ij := add_line (u i j) p l q
  have gi : D i g ∈ S.map (D i) := ⟨_,a,rfl⟩
  have ji := line_comparison (s j) (ij gi) n gi
  intro k
  by_cases e : D k h = 0
  · exact (add_line (u k j) p e q).trans ji
  have ik := add_line (u i k) p l e
  exact line_comparison (s k) (ik gi) n gi

end Rank41.Seven

#print axioms Rank41.Seven.common_image

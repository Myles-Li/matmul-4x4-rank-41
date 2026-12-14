import PairScreens
import HighChart

/-! # The span of the columns of a pencil under projection -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open Filter Topology


open CoefficientRankSum RectangularCompletion

abbrev pencilImage (A N : LabelRead) (y : V) :=
  ray (entries A *ᵥ y) ⊔ ray (entries N *ᵥ y)

abbrev supportSpace (A N : LabelRead) := cols (entries A) ⊔ cols (entries N)

theorem Same.images {A N U W : LabelRead} (s : Same A N U W) (y : V) :
    pencilImage A N y = pencilImage U W y := by
  have eq (a : V) (A N : LabelRead) :
      pencilImage A N y ≤ perp a ↔
        A (vecMulVec a y) = 0 ∧ N (vecMulVec a y) = 0 := by
    rw [pencilImage,sup_le_iff,ray,ray,Submodule.span_singleton_le_iff_mem,
      Submodule.span_singleton_le_iff_mem,read_outer,read_outer]
    rfl
  apply le_antisymm
  · intro z hz
    by_contra bad
    obtain ⟨a,m,k⟩ := separate_vec bad
    have l : pencilImage U W y ≤ perp a := fun x hx => (dotProduct_comm a x).trans (k x hx)
    have h := (eq a A N).mpr ((s _).mpr ((eq a U W).mp l))
    exact m ((dotProduct_comm z a).trans (h hz))
  intro z hz
  by_contra bad
  obtain ⟨a,m,k⟩ := separate_vec bad
  have l : pencilImage A N y ≤ perp a := fun x hx => (dotProduct_comm a x).trans (k x hx)
  have h := (eq a U W).mpr ((s _).mp ((eq a A N).mp l))
  exact m ((dotProduct_comm z a).trans (h hz))

theorem support_le {A N : LabelRead} {D : Submodule ℂ V} :
    supportSpace A N ≤ D ↔ ∀ y, pencilImage A N y ≤ D := by
  constructor
  · intro l y
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (l (Submodule.mem_sup_left (cols_mem _ _)))) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (l (Submodule.mem_sup_right (cols_mem _ _))))
  intro h
  apply sup_le
  · rintro _ ⟨x,rfl⟩
    exact h x (Submodule.mem_sup_left (in_ray _))
  rintro _ ⟨x,rfl⟩
  exact h x (Submodule.mem_sup_right (in_ray _))

theorem Same.support {A N U W : LabelRead} (s : Same A N U W) :
    supportSpace A N = supportSpace U W := by
  apply le_antisymm <;> apply support_le.mpr <;> intro y
  · rw [s.images]
    exact support_le.mp le_rfl y
  rw [← s.images]
  exact support_le.mp le_rfl y

theorem view_range (A N : LabelRead) (T : End ℂ V) (x : V) :
    LinearMap.range (viewPair (T.comp (entries A).mulVecLin) (T.comp (entries N).mulVecLin) x) =
    (pencilImage A N x).map T := by
  rw [viewPair_range,pencilImage,Submodule.map_sup,ray,ray,Submodule.map_span,
    Submodule.map_span,Set.image_singleton,Set.image_singleton]
  rfl

theorem screen_low {A N : LabelRead} (h : Nice A N) (T : End ℂ V)
    (low : ∀ x, finrank ℂ ((pencilImage A N x).map T) ≤ 1)
    (big : 2 ≤ finrank ℂ ((supportSpace A N).map T)) :
    ∃ c : ℂ, cols (entries N - c • entries A) ≤ LinearMap.ker T := by
  have b := big
  rw [supportSpace,Submodule.map_sup,cols,cols,← LinearMap.range_comp,← LinearMap.range_comp] at b
  obtain ⟨c,p⟩ := low_pair (g := T.comp (entries N).mulVecLin) (f := T.comp (entries A).mulVecLin) (by
    intro x
    rw [← viewPair_range,view_range]
    exact low x) b (by
    by_contra! e
    have z : cols (entries A) ≤ LinearMap.ker T := by
      rintro _ ⟨v,rfl⟩
      exact e v
    have a := h.high.trans (Submodule.finrank_mono z)
    have k := big.trans (Submodule.finrank_mono (show (supportSpace A N).map T ≤ LinearMap.range T by rintro _ ⟨x,_,rfl⟩;exact ⟨_,rfl⟩))
    have t := T.finrank_range_add_finrank_ker
    rw [dimV] at t
    exact (by decide : ¬ 2 + 3 ≤ 4) ((Nat.add_le_add k a).trans t.le))
  · refine ⟨c,?_⟩
    rintro _ ⟨x,rfl⟩
    change T ((entries N - c • entries A) *ᵥ x) = 0
    rw [sub_mulVec,smul_mulVec,map_sub,map_smul,sub_eq_zero]
    exact p x

end Rank41.Pencil

#print axioms Rank41.Pencil.Same.images
#print axioms Rank41.Pencil.screen_low

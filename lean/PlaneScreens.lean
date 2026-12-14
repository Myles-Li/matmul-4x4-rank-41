import TwoPlaneImages
import InnerSection

/-! # A two-dimensional projected read must survive on every eligible pencil -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open Filter Topology

open CoefficientRankSum RectangularCompletion


open Restriction
open scoped Classical

variable {A N : LabelRead}

def readoff (A : LabelRead) : End ℂ V := (entries A).transpose.mulVecLin

theorem screen_kernel (h : Nice A N) (T : End ℂ V)
    (low : ∀ x, finrank ℂ ((pencilImage A N x).map T) ≤ 1)
    (big : 2 ≤ finrank ℂ ((supportSpace A N).map T)) :
    finrank ℂ (supportSpace A N) = 4 ∧
    ∃ c : ℂ, (entries N - c • entries A).rank = 2 ∧
      cols (entries N - c • entries A) ≤ LinearMap.ker T := by
  obtain ⟨c,m⟩ := screen_low h T low big
  let U := supportSpace A N
  have q : cols (entries N - c • entries A) ≤ U := by
    rintro _ ⟨x,rfl⟩
    change (entries N - c • entries A) *ᵥ x ∈ U
    rw [sub_mulVec,smul_mulVec]
    exact U.sub_mem (Submodule.mem_sup_right (cols_mem _ _))
      (U.smul_mem _ (Submodule.mem_sup_left (cols_mem _ _)))
  have l := Submodule.finrank_mono (le_inf q m)
  rw [dimCols] at l
  have k : (LinearMap.ker (T.domRestrict U)).map U.subtype = U ⊓ LinearMap.ker T := by
    ext x
    constructor
    · rintro ⟨w,p,rfl⟩; exact ⟨w.property,p⟩
    · rintro ⟨p,q⟩; exact ⟨⟨x,p⟩,q,rfl⟩
  rw [← k,Submodule.finrank_map_subtype_eq] at l
  have d := (T.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at d
  have p := h.diff c
  have v := U.finrank_le.trans dimV.le
  change 2 ≤ finrank ℂ (U.map T) at big
  change finrank ℂ U = 4 ∧ _
  have t := (show ∀ a b d e : ℕ, a ≤ b → 2 ≤ a → 2 ≤ d → d+b=e → e ≤ 4 →
      e = 4 ∧ a = 2 by intros; omega) _ _ _ _ l p big d v
  exact ⟨t.1,c,t.2,m⟩

def masked (F : Square ℂ (Fin 40)) (D : Submodule ℂ V) :=
  Finset.univ.filter (fun i => D ≤ LinearMap.ker (readoff (F.right i)))

theorem masked_bound (F : Square ℂ (Fin 40)) (h : Correct F) {D : Submodule ℂ V}
    (d : finrank ℂ D = 2) : (masked F D).card ≤ 8 := by
  have a := ann_dim D
  apply plane_cap F.transpose (ann D) (transpose_correct h) (by simp) _ (by omega)
  intro i hi
  rintro _ ⟨v,rfl⟩
  apply ann_iff.mpr
  intro x hx
  have q : F.transpose.left i (vecMulVec v x) = 0 := by
    change F.right i (trMat (vecMulVec v x)) = 0
    rw [Pencil.tr_outer,read_outer']
    have k : readoff (F.right i) x = 0 := (Finset.mem_filter.mp hi).2 hx
    rw [show (entries (F.right i)).transpose *ᵥ x = 0 from k,zero_dotProduct]
  rw [read_outer'] at q
  exact q

theorem low_all (F : Square ℂ (Fin 40)) (h : Correct F) (I : Finset (Fin 40))
    (two : I.card = 2) (D : Submodule ℂ V) (d : 3 ≤ finrank ℂ D)
    (t : ∀ i ∉ I, finrank ℂ (D.map (readoff (F.right i))) ≤ 1) : False := by
  have m : ∃ y : V, y ≠ 0 ∧ perp y ≤ D := by
    by_cases e : D = ⊤
    · exact ⟨(1 : V),one_ne_zero,le_top.trans e.ge⟩
    obtain ⟨x,_,k⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr e)
    obtain ⟨y,hx,p⟩ := separate_vec k
    have ny : y ≠ 0 := by intro g; rw [g,dotProduct_zero] at hx; exact hx rfl
    have z := Submodule.eq_of_le_of_finrank_le
      (show D ≤ perp y from fun w hw => (dotProduct_comm y w).trans (p w hw))
      ((perp_dim ny).le.trans d)
    exact ⟨y,ny,z.ge⟩
  obtain ⟨y,ny,o⟩ := m
  have b := section_rank_sum F h ny I (by
    intro i hi
    have p := ann_dim (D.map (readoff (F.right i)))
    have a := t i hi
    refine ⟨ann (D.map (readoff (F.right i))),(show ∀ m n : ℕ, m+n=4 → m≤1 → 3≤n by intros;omega) _ _ p a,?_⟩
    intro z hz w hw
    rw [read_outer',dotProduct_comm]
    exact ann_iff.mp hw _ ⟨_,o hz,rfl⟩)
  rw [two,Fintype.card_fin] at b
  contradiction

end Rank41.Pencil

#print axioms Rank41.Pencil.masked_bound
#print axioms Rank41.Pencil.low_all

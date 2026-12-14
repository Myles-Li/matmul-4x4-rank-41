import AffinePeak
import DualPair

/-! # Maximal two-column tests in the opposite orientation -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open Filter Topology


open CoefficientRankSum RectangularCompletion
open scoped Matrix.Norms.Elementwise

def viewPair (f g : V →ₗ[ℂ] V) : V →ₗ[ℂ] (ℂ × ℂ) →ₗ[ℂ] V where
  toFun x := (LinearMap.fst ℂ ℂ ℂ).smulRight (f x) + (LinearMap.snd ℂ ℂ ℂ).smulRight (g x)
  map_add' x y := by
    apply LinearMap.ext
    intro a
    simp [smul_add]
    abel
  map_smul' c x := by
    apply LinearMap.ext
    intro a
    simp [smul_add,smul_smul,mul_comm]

theorem viewPair_range (f g : V →ₗ[ℂ] V) (x : V) :
    LinearMap.range (viewPair f g x) = ray (f x) ⊔ ray (g x) := by
  apply le_antisymm
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    exact Submodule.add_mem_sup ((ray (f x)).smul_mem a (in_ray _))
      ((ray (g x)).smul_mem b (in_ray _))
  apply sup_le
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    exact ⟨(1,0),by simp [viewPair]⟩
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    exact ⟨(0,1),by simp [viewPair]⟩

def projected (F : Square ℂ (Fin 40)) (t : Fin 40 × Fin 40 × Fin 40) :=
  let T := (entries ((reflect F).right t.2.2)).transpose.mulVecLin
  viewPair (T.comp (entries (F.left t.1)).mulVecLin)
    (T.comp (entries (F.left t.2.1)).mulVecLin)

abbrev Screened (F : Square ℂ (Fin 40)) := MaximalAt (projected F)

theorem screened_selectable (F : Square ℂ (Fin 40)) : Selectable (Screened F) :=
  choose_ranks (projected F)

theorem low_pair {f g : V →ₗ[ℂ] V}
    (dep : ∀ x, finrank ℂ (ray (f x) ⊔ ray (g x) : Submodule ℂ V) ≤ 1)
    (high : 2 ≤ finrank ℂ (LinearMap.range f ⊔ LinearMap.range g : Submodule ℂ V))
    (ne : ∃ x, f x ≠ 0) : ∃ c : ℂ, ∀ x, g x = c • f x := by
  have m (x) (h : f x ≠ 0) : g x ∈ ray (f x) := by
    have e := Submodule.eq_of_le_of_finrank_le
      (show ray (f x) ≤ ray (f x) ⊔ ray (g x) from le_sup_left)
      ((dep x).trans (finrank_span_singleton h).ge)
    exact (sup_eq_left.mp e.symm) (in_ray _)
  by_contra bad
  have l : rk f ≤ 1 := by
    by_contra! big
    obtain ⟨w,d,e,h⟩ := independent_high f g big (not_exists.mp bad)
    have n : f w ≠ 0 := fun z => zero_ne_one ((dotProduct_zero d).symm.trans (z ▸ h.ad))
    obtain ⟨c,t⟩ := Submodule.mem_span_singleton.mp (m w n)
    have q := h.ne
    rw [← t,dotProduct_smul,h.ae,smul_zero] at q
    exact zero_ne_one q
  have z : LinearMap.range g ≤ LinearMap.range f := by
    obtain ⟨w,nw⟩ := ne
    have on (x) (a : f x ≠ 0) : g x ∈ LinearMap.range f :=
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_range_self f x)) (m x a)
    rintro _ ⟨x,rfl⟩
    by_cases h : f x = 0
    · have a := on (x+w) (by rw [map_add,h,zero_add]; exact nw)
      rw [map_add] at a
      exact ((LinearMap.range f).add_mem_iff_left (on w nw)).mp a
    exact on _ h
  rw [sup_eq_left.mpr z] at high
  exact (not_le.mpr high) l

end Rank41.Pencil

#print axioms Rank41.Pencil.screened_selectable
#print axioms Rank41.Pencil.low_pair

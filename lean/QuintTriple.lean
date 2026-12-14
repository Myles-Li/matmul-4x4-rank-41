import QuintWeights

/-! # Normalizing second readings on three diagonal groups -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


abbrev TripleMask := Finset (Fin 40) × (Fin 3 → Finset (Fin 40))

def normalized (F : Square ℂ (Fin 40)) (m : TripleMask) (D E : Mat4) :=
  ∀ i ∉ m.1, (i ∈ m.2 0 ∧ F.right i D = 0) ∨ (i ∈ m.2 1 ∧ F.right i E = 0) ∨
    (i ∈ m.2 2 ∧ F.right i D = F.right i E) ∨ (F.right i D = 0 ∧ F.right i E = 0)

def tripleWalls (F : Square ℂ (Fin 40)) (m : TripleMask) : Submodule ℂ V where
  carrier := {z | ∀ D E, normalized F m D E → vecMul z D = 0 ∧ vecMul z E = 0}
  zero_mem' := fun _ _ _ => ⟨zero_vecMul _,zero_vecMul _⟩
  add_mem' := fun p q D E h => by
    simp only [add_vecMul,(p D E h).1,(p D E h).2,(q D E h).1,(q D E h).2,add_zero,and_self]
  smul_mem' := fun c _ p D E h => by
    simp only [smul_vecMul,(p D E h).1,(p D E h).2,smul_zero,and_self]

def mask (r : Radial 40) (f : Fin 3 → ℂ) : TripleMask := (r.I,fun i => r.cohort (f i))

variable {f : Fin 3 → ℂ} {B M : Mat4}

def difference (B M : Mat4) (a c : ℂ) := (c - a)⁻¹ • (M - a • B)

theorem normalize (h : Function.Injective f)
    (w : ∀ i ∉ r.I, r.F.right i M = r.ratio i * r.F.right i B)
    (p : ∀ i ∉ band r f, record r B i = 0) :
    normalized r.F (mask r f) (difference B M (f 0) (f 2)) (difference B M (f 1) (f 2)) := by
  intro i n
  change i ∉ r.I at n
  have e (a : ℂ) : r.F.right i (difference B M a (f 2)) =
      (f 2 - a)⁻¹ * ((r.ratio i - a) * r.F.right i B) := by
    rw [difference,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,w i n,sub_mul]
  by_cases m : i ∈ band r f
  · obtain ⟨_,j,l⟩ := in_band.mp m
    have g : i ∈ (mask r f).2 j := r.cohort_mem.mpr ⟨n,l⟩
    fin_cases j
    · exact .inl ⟨g,by simp [e,l]⟩
    · exact .inr (.inl ⟨g,by simp [e,l]⟩)
    have j₀ : f 2 - f 0 ≠ 0 := sub_ne_zero.mpr (h.ne (by decide))
    have j₁ : f 2 - f 1 ≠ 0 := sub_ne_zero.mpr (h.ne (by decide))
    refine .inr (.inr (.inl ⟨g,?_⟩))
    change r.ratio i = f 2 at l
    rw [e,e,l,inv_mul_cancel_left₀ j₀,inv_mul_cancel_left₀ j₁]
  have z := p i m
  rw [record_on B n] at z
  exact .inr (.inr (.inr (by simp [e,z])))

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.normalize

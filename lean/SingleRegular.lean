import SilentObservation
import ChartRanks
import OuterFiber

/-! # Generic separation of single-anchor restrictions -/

noncomputable section
namespace Rank41.Three
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Restriction Pencil Filter Topology


variable {n : ℕ} (F : Square ℂ (Fin n)) (i : Fin n)

def reads (j : Fin n) : V →ₗ[ℂ] V →ₗ[ℂ] ℂ × ℂ where
  toFun y := (evalCol (F.left i) y).prod (evalCol (F.left j) y)
  map_add' y z := by
    apply LinearMap.ext
    intro x
    simp [vecMulVec_add]
  map_smul' t y := by
    apply LinearMap.ext
    intro x
    simp [vecMulVec_smul]

def Independent (j : Fin n) := ∀ c : ℂ, F.left j ≠ c • F.left i

theorem high_onto (hi : 2 ≤ (entries (F.left i)).rank) {j : Fin n} (hj : Independent F i j) :
    ∃ y, Function.Surjective (reads F i j y) := by
  let A := entries (F.left i)
  let B := entries (F.left j)
  have ne (c : ℂ) : ¬ ∀ v : V, B.mulVecLin v = c • A.mulVecLin v := by
    intro h
    apply hj c
    apply entries_inj
    rw [map_smul]
    apply Matrix.mulVec_injective
    funext w
    rw [smul_mulVec]
    exact h w
  obtain ⟨y,d,e,a⟩ := independent_high A.mulVecLin B.mulVecLin hi ne
  exact ⟨y,(col_tests (A := F.left i) (N := F.left j) a).onto⟩

structure Good (y : V) : Prop where
  det : Detects F y
  openR : Outside (Radial.readImages F) y
  one : ∃ d, evalCol (F.left i) y d = 1
  pairs : ∀ j, Independent F i j → Function.Surjective (reads F i j y)

theorem regular_single (hi : 2 ≤ (entries (F.left i)).rank) : ∃ y, Good F i y := by
  obtain ⟨d,_,a,_,hd,_,_⟩ := rank_two_pivot F i hi
  let L := LinearMap.ker (evalRow (F.left i) d)
  let H := Sum.elim (rowDetect F) (Sum.elim (Radial.readImages F) (fun _ : Unit => L))
  obtain ⟨w,_,p⟩ := general_vector (X := V) (by rw [dimV]; decide) H
  obtain ⟨y,h,m⟩ := maximize_open (reads F i) (Outside H) ⟨w,p⟩
    (fun v o z => o.along (cont_step v z) (step_zero _ _))
  refine ⟨y,detects_of_outside (fun s => h (.inl s)),fun j => h (.inr (.inl j)),?_,?_⟩
  · have v : evalCol (F.left i) y d ≠ 0 := by
      intro e
      have top : L = ⊤ := h (.inr (.inr ())) e
      have z : a ∈ L := by rw [top]; trivial
      exact one_ne_zero (hd.symm.trans z)
    exact ⟨(evalCol (F.left i) y d)⁻¹ • d,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ v]⟩
  intro j hj
  obtain ⟨z,hz⟩ := high_onto F i hi hj
  have d' := m j z
  rw [rk,LinearMap.range_eq_top.mpr hz,finrank_top] at d'
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) d'))

end Rank41.Three

#print axioms Rank41.Three.regular_single

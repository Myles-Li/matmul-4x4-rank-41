import PolesPrescribe

/-! # Ordering the four labels of a missing row -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {r : Radial 40} {s : Finset (Fin 40)} {f : Family r}

open Pencil


theorem Row.support (p : Row r s) {i : Fin 40} {u : r.pairSpace}
    (n : p.weight i ≠ 0) (x : word r u i ≠ 0) : i ∈ s := by
  rw [word_at,send_apply] at x
  apply on_group p.test _ _ n
  · intro m
    exact x (by rw [r.silent _ m,zero_mul])
  · intro z
    exact x (by rw [z,LinearMap.zero_apply,mul_zero])

theorem Row.surj_label (p : Row r s) {u : r.pairSpace}
    (full : Function.Surjective (syn r u)) : ∃ i : ↥s, word r u i ≠ 0 := by
  have ex : ∃ i, p.weight i ≠ 0 ∧ word r u i ≠ 0 := by
    by_contra! no
    have e : p.C ∈ testsOn r.F (hidden r u) := fun i hi => by_contradiction fun h =>
      hi (hidden_iff.mpr (no i h))
    have a := syn_dim u
    rw [rk,LinearMap.range_eq_top.mpr full,finrank_top,dimM] at a
    have l := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr e)
    rw [finrank_span_singleton p.nonzero] at l
    exact (show ∀ a : ℕ, 16+a = 16 → 1 ≤ a → False by intros; omega) _ a l
  obtain ⟨i,n,x⟩ := ex
  exact ⟨⟨i,p.support n x⟩,x⟩

structure Quad (f : Family r) (s : Finset (Fin 40)) where
  p : Row r s
  j : Fin 4 ≃ ↥s
  d : Fin 4
  regular : word r f.v (j 0) ≠ 0
  good : ∀ i : Fin 4, p.weight (j i) ≠ 0
  shift : ∀ w : Fin 4 → ℂ, ∃ (y : V) (a : ℂ), ∀ i, measure r d (j i) y = w i + a

theorem quad_exists (f : Family r) (full : Function.Surjective (syn r f.v))
    (e : Eligible (entries r.A) (entries r.N)) (four : s.card = 4) (p : Row r s) :
    Nonempty (Quad f s) := by
  obtain ⟨i,n⟩ := p.surj_label full
  let a : Fin 4 ≃ ↥s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,four])).symm
  let j := (Equiv.swap 0 (a.symm i)).trans a
  have hj : j 0 = i := by simp [j]
  obtain ⟨d,nd⟩ : ∃ d, p.c d ≠ 0 := by
    by_contra! k
    exact p.nc (funext k)
  refine ⟨⟨p,j,d,by rw [hj]; exact n,fun k => p.weight_ne f.inf.cov e four (j k),?_⟩⟩
  intro w
  obtain ⟨y,z,h⟩ := p.prescribe f.inf.cov e four nd (w ∘ j.symm)
  exact ⟨y,z,fun k => by simpa only [Function.comp_apply,j.symm_apply_apply] using h (j k)⟩

end Rank41.Poles

#print axioms Rank41.Poles.quad_exists


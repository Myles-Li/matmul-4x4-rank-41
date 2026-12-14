import TwvSpace

/-! # Simultaneous maximal ranks on arbitrary finite spaces -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial



open Pencil

theorem all_selectable {ι : Type} [Fintype ι] (P : ι → V → Prop)
    (h : ∀ i, Selectable (P i)) : Selectable (fun y => ∀ i, P i y) := by
  suffices q : ∀ s : Finset ι, Selectable (fun y => ∀ i ∈ s, P i y) by
    simpa using q Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_,?_⟩
    · intro Q m _
      simpa using m
    intro x _ u _ _
    simp
  | insert i s hi ih =>
    simpa only [Finset.forall_mem_insert] using (h i).and ih

theorem select_linear {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module ℂ X] [Module ℂ Y] [Module.Finite ℂ X] [Module.Finite ℂ Y]
    (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) : Selectable (fun y => ∀ z, rk (A z) ≤ rk (A y)) := by
  let X' := Fin (finrank ℂ X) → ℂ
  let Y' := Fin (finrank ℂ Y) → ℂ
  let e : X' ≃ₗ[ℂ] X := LinearEquiv.ofFinrankEq _ _ (by simp [X'])
  let f : Y ≃ₗ[ℂ] Y' := LinearEquiv.ofFinrankEq _ _ (by simp [Y'])
  let A' : V →ₗ[ℂ] X' →ₗ[ℂ] Y' :=
    { toFun := fun y => (f.toLinearMap.comp (A y)).comp e.toLinearMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have eq (y : V) : rk (A' y) = rk (A y) := by
    change finrank ℂ (LinearMap.range ((f.toLinearMap.comp (A y)).comp e.toLinearMap)) = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
      LinearMap.range_comp,f.finrank_map_eq]
  have h := choose_ranks (fun _ : Unit => A')
  change Selectable (fun y => ∀ _ : Unit, ∀ z : V, rk (A' z) ≤ rk (A' y)) at h
  simpa only [eq,forall_const] using h

end Rank41.Twv

#print axioms Rank41.Twv.all_selectable
#print axioms Rank41.Twv.select_linear

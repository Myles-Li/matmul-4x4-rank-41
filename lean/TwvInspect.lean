import TwvBroadArray

/-! # At least eight dimensions for each independent coefficient -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


variable {E U : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

namespace Coordinates
variable (C : E →ₗ[ℂ] U →ₗ[ℂ] V)

theorem inspect_one (d : finrank ℂ E = 3) (p : Regular C) (X : Submodule ℂ (Tuples U))
    {A : Submodule ℂ E} (a : finrank ℂ A = 1) :
    finrank ℂ (LinearMap.ker (inspect C X A)) ≤ 12 := by
  obtain ⟨e,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show A ≠ ⊥ by intro h; rw [h,finrank_bot] at a; contradiction)
  let K := LinearMap.ker (inspect C X A)
  have k (x : K) (i) : x.val.val i ∈ LinearMap.ker (C e) := by
    have t : array C x.val.val e = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) ⟨e,m⟩
    exact funext fun j => congrArg (fun M : Mat4 => M i j) t
  let f : K →ₗ[ℂ] Fin 4 → LinearMap.ker (C e) :=
    { toFun := fun x i => ⟨_,k x i⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have i : Function.Injective f := fun x y h => Subtype.ext (Subtype.ext
    (funext fun j => congrArg (fun v : LinearMap.ker (C e) => v.val) (congrFun h j)))
  apply (LinearMap.finrank_le_finrank_of_injective i).trans
  have l := kernel_bound C d p n
  simpa [finrank_pi_fintype] using Nat.mul_le_mul_left 4 l

omit [FiniteDimensional ℂ U] in
theorem inspect_two (p : Regular C) (X : Submodule ℂ (Tuples U))
    {A : Submodule ℂ E} (a : 2 ≤ finrank ℂ A) : Function.Injective (inspect C X A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  apply Subtype.ext
  by_contra n
  have l : A ≤ LinearMap.ker (array C x.val) := fun u m =>
    LinearMap.congr_fun e ⟨u,m⟩
  exact (by decide : ¬2 ≤ 1) (a.trans ((Submodule.finrank_mono l).trans (small_kernel C p n)))

theorem expansion (d : finrank ℂ E = 3) (q : finrank ℂ U = 6) (p : Regular C)
    (b : r.BroadColumns) : Expands r (measured C) := by
  intro A B h
  let X := LinearMap.ker B.subtype.flip
  have l := tests_lower q B
  have s := inspect_rank C A X (r := r) (fun _ m => in_pencil C h m)
  have v := A.finrank_le.trans d.le
  change 24 ≤ finrank ℂ B + finrank ℂ X at l
  interval_cases z : finrank ℂ A
  · simp
  · have k := inspect_one C d p X z
    have w := (inspect C X A).finrank_range_add_finrank_ker
    omega
  · rw [LinearMap.finrank_range_of_inj (inspect_two C p X z.ge)] at s
    omega
  · have f : A = ⊤ := Submodule.eq_top_of_finrank_eq (z.trans d.symm)
    have zero : X = ⊥ := by
      apply bot_unique
      intro x m
      exact total C d p b (fun e => in_pencil C h m _ (by rw [f]; exact Submodule.mem_top))
    rw [zero,finrank_bot] at l
    omega

end Coordinates

end Rank41.Twv

#print axioms Rank41.Twv.Coordinates.expansion

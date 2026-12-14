import PlainWitness

/-! # All twelve tests are needed for two independent columns -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

namespace Pencil2
variable {E U : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {C : E →ₗ[ℂ] U →ₗ[ℂ] V} {r : Radial 40}
open Coordinates

abbrev Scores (U : Type) [AddCommGroup U] [Module ℂ U] := Tuples U →ₗ[ℂ] ℂ

omit [FiniteDimensional ℂ E] in
theorem test_bound (d : finrank ℂ U = 3) (B : Submodule ℂ (Scores U)) :
    12 ≤ finrank ℂ B + finrank ℂ (LinearMap.ker B.subtype.flip) := by
  have z : finrank ℂ (Tuples U) = 12 := by simp [Tuples,Module.finrank_pi_fintype,d]
  have b := B.subtype.flip.finrank_range_add_finrank_ker
  have u := Submodule.finrank_le (LinearMap.range B.subtype.flip)
  rw [finrank_linearMap,finrank_self,mul_one] at u
  rw [← z,← b]
  exact Nat.add_le_add_right u _

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ U] in
theorem Pair.array_inj (a : Pair C) {e : E} (n : e ≠ 0) :
    Function.Injective ((array C).flip e) := by
  intro x y h
  exact funext fun i => a.inj e n (funext fun j => congrArg (fun M : Mat4 => M i j) h)

omit [FiniteDimensional ℂ E] in
theorem Pair.single (a : Pair C) {e : E} (n : e ≠ 0) (B : Submodule ℂ (Scores U))
    (h : ∀ M ∈ firstSlot r, measured C M e ∈ B) : 10 ≤ finrank ℂ B := by
  let X := LinearMap.ker B.subtype.flip
  have l : X.map ((array C).flip e) ≤ orthMat (firstSlot r) := by
    rintro _ ⟨x,m,rfl⟩
    apply (orthMat_iff _ _).mpr
    intro M t
    rw [pairing_swap]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp m) ⟨_,h M t⟩
  have k := Submodule.finrank_mono l
  have i : Function.Injective (((array C).flip e).domRestrict X) :=
    fun _ _ h => Subtype.ext (a.array_inj n h)
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj i] at k
  have y := orthMat_dim (firstSlot r)
  rw [first_dim] at y
  have z := test_bound a.three B
  change 12 ≤ finrank ℂ B + finrank ℂ X at z
  omega

omit [FiniteDimensional ℂ E] in
theorem Pair.all (a : Pair C) (b : r.BroadColumns) (B : Submodule ℂ (Scores U))
    (h : ∀ M ∈ firstSlot r, ∀ e, measured C M e ∈ B) : 12 ≤ finrank ℂ B := by
  have z := test_bound a.three B
  have k : LinearMap.ker B.subtype.flip = ⊥ := by
    apply bot_unique
    intro x m
    change x = 0
    by_contra n
    have u : Function.Injective (array C x) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro e y
      by_contra g
      exact n (a.array_inj g (y.trans (map_zero _).symm))
    have t : LinearMap.range (array C x) = orthMat (firstSlot r) := by
      apply Submodule.eq_of_le_of_finrank_le
      · rintro _ ⟨e,rfl⟩
        exact in_pencil C (A := ⊤) (fun M p f _ => h M p f) m e Submodule.mem_top
      rw [LinearMap.finrank_range_of_inj u,a.two]
      have j := orthMat_dim (firstSlot r)
      rw [first_dim] at j
      omega
    have v := (Submodule.span ℂ (Set.range x)).finrank_le
    rw [finrank_span_eq_card (independent C b t.ge),Fintype.card_fin,a.three] at v
    contradiction
  rwa [k,finrank_bot,add_zero] at z

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.Pair.single
#print axioms Rank41.Twv.Pencil2.Pair.all

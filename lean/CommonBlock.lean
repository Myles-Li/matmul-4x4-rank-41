import CubeEquality

/-! # A common three-by-three support cannot contain all high coefficients -/

noncomputable section
namespace Rank41.Wide
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Triangular
variable {ι : Type} [Fintype ι] (F : Square ℂ ι)


def lowTests (S : Finset ι) : Cube →ₗ[ℂ] (∀ i : ↥S, cols (first F i)) :=
  LinearMap.pi fun i => (front F i).codRestrict _ (front_mem F i)

theorem low_rank (S : Finset ι) (d : ∀ i ∈ S, (first F i).rank ≤ 1) :
    rk (lowTests F S) ≤ S.card := by
  have h := Submodule.finrank_le (LinearMap.range (lowTests F S))
  rw [finrank_pi_fintype] at h
  have k : ∑ i : S, finrank ℂ (cols (first F i)) ≤ ∑ _i : S, (1 : ℕ) :=
    Finset.sum_le_sum fun i _ => d i i.property
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul,mul_one] at k
  exact h.trans k

def turning (D : Submodule ℂ V) : Cube →ₗ[ℂ] D →ₗ[ℂ] Mat4 where
  toFun X :=
    { toFun := fun v => swap v.val X
      map_add' := fun _ _ => swap_add _ _ X
      map_smul' := fun _ _ => swap_smul _ _ X }
  map_add' X Y := LinearMap.ext fun v => map_add (swap v.val) X Y
  map_smul' c X := LinearMap.ext fun v => map_smul (swap v.val) c X


omit [Fintype ι] in
theorem zero_low (S : Finset ι) (X : LinearMap.ker (lowTests F S))
    (i : ι) (hi : i ∈ S) (u : V) : signal F i ((first F i).transpose *ᵥ u) X.val = 0 := by
  rw [← front_dot]
  have a : lowTests F S X.val = 0 := X.property
  have e : front F i X.val = 0 := congrArg Subtype.val (congrFun a ⟨i,hi⟩)
  rw [e,dotProduct_zero]

theorem turn_inj (h : Correct F) (D : Submodule ℂ V) (S : Finset ι)
    (rows : ∀ i ∉ S, rowSpace (first F i) ≤ D) :
    Function.Injective ((turning D).domRestrict (LinearMap.ker (lowTests F S))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X e
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  change X.val u = 0
  rw [flatten F h X.val u]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ S
  · rw [zero_low F S X i hi,zero_smul]
  have m := rows i hi (cols_mem (first F i).transpose u)
  have eq : swap ((first F i).transpose *ᵥ u) X.val = 0 := LinearMap.congr_fun e (⟨_,m⟩ : D)
  rw [signal,LinearMap.comp_apply,eq,map_zero,zero_smul]

theorem turn_zero (h : Correct F) (S : Finset ι) {x : V}
    (zero : ∀ i ∉ S, (first F i).transpose *ᵥ x = 0)
    (X : LinearMap.ker (lowTests F S)) : X.val x = 0 := by
  rw [flatten F h X.val x]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ S
  · rw [zero_low F S X i hi,zero_smul]
  rw [zero i hi,signal,LinearMap.comp_apply,swap_zero,map_zero,zero_smul]

theorem turn_bound {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (D : Submodule ℂ V) {x : V} (nx : x ≠ 0) (L : A →ₗ[ℂ] D →ₗ[ℂ] Mat4)
    (inj : Function.Injective L) (c : ∀ X v, vecMul x (L X v) = 0) :
    finrank ℂ A ≤ finrank ℂ D * 12 := by
  have e := rk_contained L (RowsOff x) (fun a b => c a b)
  rwa [rk,LinearMap.finrank_range_of_inj inj,rowsOff_dim nx] at e

theorem common_block (h : Correct F) (D : Submodule ℂ V) (d : finrank ℂ D = 3)
    {x : V} (nx : x ≠ 0) (S : Finset ι)
    (small : ∀ i ∈ S, (first F i).rank ≤ 1)
    (rows : ∀ i ∉ S, rowSpace (first F i) ≤ D)
    (zero : ∀ i ∉ S, (first F i).transpose *ᵥ x = 0) : 28 ≤ S.card := by
  let K := LinearMap.ker (lowTests F S)
  let L := (turning D).domRestrict K
  have inj := turn_inj F h D S rows
  have z (X : K) (v : D) : vecMul x (L X v) = 0 := by
    change vecMul x (swap v.val X.val) = 0
    rw [swap_dot,turn_zero F h S zero X,vecMul_zero]
  have e := turn_bound (A := ↥K) D nx L inj z
  rw [d] at e
  have f := (lowTests F S).finrank_range_add_finrank_ker
  rw [dim_cube] at f
  have l := low_rank F S small
  exact (show ∀ a b c : ℕ, a+b=64 → a≤c → b≤3*12 → 28≤c by intros; omega) _ _ _ f l e

end Rank41.Wide

#print axioms Rank41.Wide.common_block

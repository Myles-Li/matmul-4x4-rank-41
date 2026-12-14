import PlaneInputs
import VaryRank

/-! # Column fibres of a restricted multiplication problem -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Filter Motion


variable {ι : Type} [Fintype ι] (G : Square ℂ ι) (D : Submodule ℂ V)
    (T : Submodule ℂ Mat4)

/-- Row directions over one specified column. -/
abbrev fiber (x : V) := T.comap (rowOuter x)

theorem mem_fiber {x y : V} : y ∈ fiber T x ↔ vecMulVec x y ∈ T := Iff.rfl

theorem fiber_bound (h : CorrectOn G T) (col : T ≤ columnsIn D)
    {x : V} (xd : x ∈ D) (nx : x ≠ 0) :
    finrank ℂ T + finrank ℂ (pool G) ≤
      finrank ℂ (pool G) * finrank ℂ D + finrank ℂ (fiber T x) := by
  let H := pool G
  let L := (rowOuter x).domRestrict H
  have nj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w eq
    exact Subtype.ext ((vecMulVec_eq_zero.mp (show vecMulVec x w.val = 0 from eq)).resolve_left nx)
  have le : LinearMap.range L ≤ columnsIn D ⊓ rowsIn H := by
    rintro _ ⟨w,rfl⟩
    exact ⟨outer_columns xd _,outer_rows _ w.property⟩
  have a := block_bound D H (T ⊔ LinearMap.range L) (sup_le col (le.trans inf_le_left))
    (sup_le (pool_contains G T h) (le.trans inf_le_right))
  have l : T ⊓ LinearMap.range L ≤ LinearMap.range ((rowOuter x).domRestrict (fiber T x)) := by
    rintro _ ⟨m,⟨w,rfl⟩⟩
    exact ⟨⟨w.val,m⟩,rfl⟩
  have b := (Submodule.finrank_mono l).trans (LinearMap.finrank_range_le _)
  have c := Submodule.finrank_sup_add_finrank_inf_eq T (LinearMap.range L)
  rw [LinearMap.finrank_range_of_inj nj] at c
  exact c.symm.le.trans (Nat.add_le_add a b)

theorem ordinary {X Y κ : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {Z : κ → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Z i)] [Finite κ]
    (A : ∀ i, X →ₗ[ℂ] Y →ₗ[ℂ] Z i) (u : X) (nu : u ≠ 0) :
    ∃ x : X, x ≠ 0 ∧ ∀ i, ∀ w, A i x w = 0 → ∀ z, ∃ v, A i x v = A i z w := by
  classical
  let val (x : X) (i : κ) : Fin (finrank ℂ Y+1) :=
    ⟨rk (A i x), Nat.lt_succ_of_le (A i x).finrank_range_le⟩
  let E := val '' {x | x ≠ 0}
  have ne : E.Nonempty := ⟨_,u,nu,rfl⟩
  obtain ⟨_,⟨x,hx,rfl⟩,max⟩ := Set.Finite.exists_maximal (Set.toFinite E) ne
  refine ⟨x,hx,?_⟩
  intro i w hw z
  have a : ∀ᶠ t : ℂ in cofinite, val x ≤ val (z - t • x) := by
    simp only [Pi.le_def]
    apply eventually_all.mpr
    intro j
    filter_upwards [keep_rank (A j x) (A j z)] with t ht
    change rk (A j x) ≤ rk (A j (z - t • x))
    rwa [map_sub,map_smul]
  have b : ∀ᶠ t : ℂ in cofinite, z - t • x ≠ 0 := by
    by_cases p : ∃ t : ℂ, z - t • x = 0
    · obtain ⟨t,ht⟩ := p
      filter_upwards [eventually_cofinite_ne t] with v nv
      rw [sub_eq_zero.mp ht,← sub_smul]
      exact smul_ne_zero (sub_ne_zero.mpr (Ne.symm nv)) hx
    · exact Eventually.of_forall (fun t e => p ⟨t,e⟩)
  apply vary_kernel (A i x) (A i z) _ hw
  filter_upwards [a,b] with t ha hb
  rw [← map_smul,← map_sub]
  exact max ⟨_,hb,rfl⟩ ha i

theorem general_vector {X κ : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] [Finite κ] (h : 0 < finrank ℂ X) (H : κ → Submodule ℂ X) :
    ∃ x : X, x ≠ 0 ∧ ∀ i, x ∈ H i → H i = ⊤ := by
  classical
  let E (i : Option κ) := match i with
    | none => (⊥ : Submodule ℂ X)
    | some j => if H j = ⊤ then ⊥ else H j
  have a : (⊥ : Submodule ℂ X) ≠ ⊤ := by
    intro e
    have p := congrArg (fun s : Submodule ℂ X => finrank ℂ s) e
    simp at p
    omega
  have no (i) : E i ≠ ⊤ := by
    cases i with
    | none => exact a
    | some j => by_cases m : H j = ⊤ <;> simp [E,m,a]
  obtain ⟨x,n⟩ := Submodule.exists_forall_notMem_of_forall_ne_top E no
  refine ⟨x,fun e => n none (by rw [e]; exact Submodule.zero_mem _),?_⟩
  intro i hi
  by_contra e
  exact n (some i) (by simpa [E,e] using hi)

end Rank41.Restriction

#print axioms Rank41.Restriction.fiber_bound
#print axioms Rank41.Restriction.ordinary
#print axioms Rank41.Restriction.general_vector

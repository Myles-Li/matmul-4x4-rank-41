import ColAlgebra
import ColumnExclusion

/-! # Independent square products forced by linear components -/

noncomputable section
namespace Rank41.Column
open Module Matrix Rank41.Incidence

open Restriction Pencil Radial


variable {ι X : Type} [Fintype ι] [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

omit [Fintype ι] [FiniteDimensional ℂ X] in
theorem full_value [Finite ι] (A : X →ₗ[ℂ] ι → ℂ) :
    ∃ a, ∀ i, A a i = 0 → ∀ y, A y i = 0 := by
  classical
  let I := {i : ι // ∃ x, A x i ≠ 0}
  let H (i : I) := LinearMap.ker ((LinearMap.proj i.val).comp A)
  have h (i : I) : H i ≠ ⊤ := by
    obtain ⟨x,m⟩ := i.property
    intro e
    exact m (show x ∈ H i by rw [e]; trivial)
  obtain ⟨x,g⟩ := Submodule.exists_forall_notMem_of_forall_ne_top H h
  refine ⟨x,fun i hi y => ?_⟩
  by_contra t
  exact g ⟨i,y,t⟩ hi

theorem square_start (A : X →ₗ[ℂ] ι → ℂ) (x : X →ₗ[ℂ] V)
    (ker : ∀ a, A a = 0 → x a = 0) (S : Submodule ℂ (ι → ℂ))
    (m : ∀ a b, A a * A b ∈ S) : rk x ≤ finrank ℂ S := by
  obtain ⟨u,h⟩ := full_value A
  let L := (LinearMap.mulLeft ℂ (A u)).comp A
  have s : LinearMap.range L ≤ S := by rintro _ ⟨a,rfl⟩; exact m u a
  refine le_trans (rk_mono (a := L) (b := x) ?_) (Submodule.finrank_mono s)
  intro y e
  apply ker
  funext i
  exact (mul_eq_zero.mp (show A u i * A y i = 0 from congrFun e i)).elim
    (fun k => h i k y) id

omit [FiniteDimensional ℂ X] in
theorem square_step (A : X →ₗ[ℂ] ι → ℂ) (x : X →ₗ[ℂ] V)
    (t : X →ₗ[ℂ] ℂ) (W : (ι → ℂ) →ₗ[ℂ] V)
    (S : Submodule ℂ (ι → ℂ)) (m : ∀ a b, A a * A b ∈ S)
    (p : ∀ a b, W (A a * A b) = t a • x b + t b • x a)
    (u : X) (h : t u ≠ 0) :
    rk x + finrank ℂ (S ⊓ LinearMap.ker W : Submodule ℂ (ι → ℂ)) ≤ finrank ℂ S := by
  let D := W.domRestrict S
  have sub (a b) : t a • x b + t b • x a ∈ LinearMap.range D :=
    ⟨⟨_,m a b⟩,p a b⟩
  have hx : x u ∈ LinearMap.range D := by
    apply ((LinearMap.range D).smul_mem_iff (show t u + t u ≠ 0 from by
      rw [← two_mul];exact mul_ne_zero (by norm_num) h)).mp
    rw [add_smul]
    exact sub u u
  have r : LinearMap.range x ≤ LinearMap.range D := by
    rintro _ ⟨a,rfl⟩
    exact ((LinearMap.range D).smul_mem_iff h).mp
      (((LinearMap.range D).add_mem_iff_left ((LinearMap.range D).smul_mem (t a) hx)).mp (sub u a))
  have k : S ⊓ LinearMap.ker W ≤ (LinearMap.ker D).map S.subtype := by
    intro a e
    exact ⟨⟨a,e.1⟩,e.2,rfl⟩
  have l := Submodule.finrank_mono k
  rw [Submodule.finrank_map_subtype_eq] at l
  exact (Nat.add_le_add (Submodule.finrank_mono r) l).trans_eq D.finrank_range_add_finrank_ker

theorem eval_cost (A : X →ₗ[ℂ] ι → ℂ) (x : X →ₗ[ℂ] V)
    (ker : ∀ a, A a = 0 → x a = 0) (t : X →ₗ[ℂ] ℂ) (W : (ι → ℂ) →ₗ[ℂ] V)
    (S : Submodule ℂ (ι → ℂ)) (m : ∀ a b, A a * A b ∈ S)
    (p : ∀ a b, W (A a * A b) = t a • x b + t b • x a)
    (u : X) (h : t u ≠ 0) :
    rk x + rk (x.domRestrict (LinearMap.ker t)) ≤ finrank ℂ S := by
  refine le_trans (Nat.add_le_add_left ?_ _) (square_step A x t W S m p u h)
  apply square_start (A.domRestrict (LinearMap.ker t)) (x.domRestrict (LinearMap.ker t)) (fun a => ker a.val)
  intro a b
  refine ⟨m a.val b.val,LinearMap.mem_ker.mpr ?_⟩
  change W (A a.val * A b.val) = 0
  rw [p,LinearMap.mem_ker.mp a.property,LinearMap.mem_ker.mp b.property,zero_smul,zero_smul,add_zero]

theorem drop_one (x : X →ₗ[ℂ] V) (t : X →ₗ[ℂ] ℂ) :
    rk x ≤ 1 + rk (x.domRestrict (LinearMap.ker t)) :=
  (rk_restrict t x).trans (Nat.add_le_add ((Submodule.finrank_le _).trans (finrank_self _).le) le_rfl)

end Rank41.Column

#print axioms Rank41.Column.eval_cost

import TwvArray
import TwvArrayCount

/-! # Full column support precludes nonzero dual arrays -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


variable {E U : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

namespace Coordinates
variable (C : E →ₗ[ℂ] U →ₗ[ℂ] V)

omit [FiniteDimensional ℂ U] in
theorem small_kernel (p : Regular C) {x : Tuples U} (n : x ≠ 0) :
    finrank ℂ (LinearMap.ker (array C x)) ≤ 1 := by
  obtain ⟨i,m⟩ : ∃ i, x i ≠ 0 := by
    by_contra! k
    exact n (funext k)
  apply le_trans _ (p _ m)
  apply Submodule.finrank_mono
  intro b k
  exact funext fun j => congrArg (fun M : Mat4 => M i j) (LinearMap.mem_ker.mp k)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ U] in
theorem independent (b : r.BroadColumns) {x : Tuples U}
    (f : orthMat (firstSlot r) ≤ LinearMap.range (array C x)) : LinearIndependent ℂ x := by
  rw [Fintype.linearIndependent_iff]
  intro a h
  change ∀ i, a i = (0 : V) i
  apply funext_iff.mp
  apply r.broad_null b
  have van (P : LabelRead) (m : ∀ M ∈ firstSlot r, P M = 0) (v : V) :
      P (vecMulVec a v) = 0 := by
    obtain ⟨e,k⟩ := f ((orthMat_iff _ (entries P)).mpr (by rw [pairing_entries]; exact m))
    have y : vecMul a (array C x e) = 0 := by
      have z := congrArg (C e) h
      rw [map_sum,map_zero] at z
      simp_rw [map_smul] at z
      funext j
      exact (show ∑ i, a i * C e (x i) j = 0 by
        simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
          using congrFun z j)
    rw [read_outer,← k,dotProduct_mulVec,y,zero_dotProduct]
  intro v
  exact ⟨van r.A (fun _ m => (first_iff.mp m).1) v,
    van r.N (fun _ m => (first_iff.mp m).2) v⟩

theorem total (d : finrank ℂ E = 3) (p : Regular C) (b : r.BroadColumns)
    {x : Tuples U} (h : ∀ e, array C x e ∈ orthMat (firstSlot r)) : x = 0 := by
  by_contra n
  have sur : LinearMap.range (array C x) = orthMat (firstSlot r) := by
    apply Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨e,rfl⟩; exact h e)
    have y := (array C x).finrank_range_add_finrank_ker
    rw [d] at y
    have v := orthMat_dim (firstSlot r)
    rw [first_dim] at v
    have u := small_kernel C p n
    omega
  have i := independent C b sur.ge
  obtain ⟨e,m,u⟩ : ∃ e ∈ LinearMap.ker (array C x), e ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro z
    have y := (array C x).finrank_range_add_finrank_ker
    rw [sur,z,finrank_bot,d] at y
    have v := orthMat_dim (firstSlot r)
    rw [first_dim] at v
    omega
  have l : Submodule.span ℂ (Set.range x) ≤ LinearMap.ker (C e) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact funext fun k => congrArg (fun M : Mat4 => M j k) (LinearMap.mem_ker.mp m)
  have k := (Submodule.finrank_mono l).trans (kernel_bound C d p u)
  rw [finrank_span_eq_card i,Fintype.card_fin] at k
  contradiction

end Coordinates

end Rank41.Twv

#print axioms Rank41.Twv.Coordinates.total

import TrioBounds

/-! # Eliminating output coordinates on a common kernel -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}


abbrev Index := Fin 40

def reading (r : Radial 40) (l : V) (i : Index) : V →ₗ[ℂ] ℂ := evalRow (r.F.right i) l

def Pivots (r : Radial 40) (l : V) (J : Finset Index) : Prop :=
  ∀ i ∈ J, ∃ v : V, reading r l i v = 1 ∧ ∀ j ∈ J, j ≠ i → reading r l j v = 0

abbrev rotated (r : Radial 40) := (reflect r.F).transpose

theorem on_output (r : Radial 40) (l v : V) (i : Index) :
    v ⬝ᵥ ((rotated r).output i *ᵥ l) = reading r l i v := by
  change v ⬝ᵥ ((entries (r.F.right i)).transpose *ᵥ l) = r.F.right i (vecMulVec l v)
  rw [read_outer',dotProduct_comm]

theorem Pivots.project {l : V} {J : Finset Index} (p : Pivots r l J) :
    ∃ P : End ℂ Mat4, (∀ M : Mat4, M *ᵥ l = 0 → P M = M) ∧
      ∀ i ∈ J, P ((rotated r).output i) = 0 := by
  classical
  choose v b d using (show ∀ i : ↥J, ∃ v : V, reading r l i.val v = 1 ∧
    ∀ j ∈ J, j ≠ i.val → reading r l j v = 0 from fun i => p _ i.property)
  let Q := ∑ i : ↥J, ((dotLeft (v i)).comp (atCol l)).smulRight ((rotated r).output i.val)
  have e (M : Mat4) : Q M =
      ∑ i : ↥J, (v i ⬝ᵥ (M *ᵥ l)) • (rotated r).output i.val := by
    unfold Q
    rw [LinearMap.sum_apply]
    rfl
  refine ⟨LinearMap.id - Q,fun M m => ?_,fun i h => ?_⟩
  · rw [LinearMap.sub_apply,LinearMap.id_apply,e,m]
    simp
  rw [LinearMap.sub_apply,LinearMap.id_apply,e,Finset.sum_eq_single_of_mem (⟨i,h⟩ : ↥J)
    (Finset.mem_univ _)]
  · rw [on_output,show reading r l i _ = 1 from b ⟨i,h⟩,one_smul,sub_self]
  intro j _ n
  rw [on_output,d j _ h (fun t => n (Subtype.ext t.symm)),zero_smul]

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Pivots.project

import QuintOrthogonal

/-! # Excluding a missing active output column at equality -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


theorem output_live (F : Square ℂ (Fin 40)) (h : Correct F) (i : Fin 40) : F.output i ≠ 0 := by
  intro t
  let s := Finset.univ.erase i
  have g : Correct (retain F s) := by
    intro M B
    let f : Fin 40 → Mat4 := fun k => (F.left k M * F.right k B) • F.output k
    have l : ∀ k, f k ≠ 0 → k ∈ s := by
      intro k n
      apply Finset.mem_erase.mpr
      exact ⟨fun q => n (by rw [q];unfold f;rw [t,smul_zero]),Finset.mem_univ _⟩
    exact ((Finset.sum_subtype s (fun _ => Iff.rfl) f).symm.trans
      (Fintype.sum_subset l)).trans (h _ _)
  have u := lower40 _ _ (correct_reindex g (Fintype.equivFin ↥s).symm)
  rw [Fintype.card_coe,show s = Finset.univ.erase i from rfl,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin] at u
  contradiction

def outputWalls (F : Square ℂ (Fin 40)) (ij : Fin 40 × Fin 40) : Submodule ℂ V :=
  LinearMap.ker ((F.output ij.2).vecMulLinear.comp (entries (F.left ij.1)).mulVecLin)

theorem outside_output (o : Outside (outputWalls r.F) r.y) (b : r.BroadColumns) (i : Fin 40) :
    ∃ z : V, z ⬝ᵥ r.x = 0 ∧ z ⬝ᵥ r.p = 0 ∧ vecMul z (r.F.output i) ≠ 0 := by
  by_contra! h
  have k (j : Fin 40) (hx : r.F.left j (vecMulVec r.x r.y) = 0)
      (hp : r.F.left j (vecMulVec r.p r.y) = 0) :
      cols (entries (r.F.left j)) ≤ LinearMap.ker (r.F.output i).vecMulLinear := by
    rw [read_outer,dotProduct_comm] at hx hp
    have l : r.y ∈ outputWalls r.F (j,i) := h _ hx hp
    rintro _ ⟨y,rfl⟩
    exact (show y ∈ outputWalls r.F (j,i) from (o _ l).ge Submodule.mem_top)
  have p := sup_le (k r.i r.g.ax r.pure.ap) (k r.j r.g.nx r.pure.np)
  change cols (entries r.A) ⊔ cols (entries r.N) ≤ _ at p
  rw [b] at p
  apply output_live r.F r.correct i
  apply Matrix.vecMul_injective
  funext v
  change vecMul v (r.F.output i) = vecMul v (0 : Mat4)
  rw [vecMul_zero]
  exact p Submodule.mem_top

theorem invisible_test {z : V} (h : z ⬝ᵥ r.x = 0) (j : z ⬝ᵥ r.p = 0)
    (b : V) : diag r.F r.X (weight r (vecMulVec z b)) ∈ invisible r := by
  constructor
  · apply (Rank41.off_iff _ _).mpr
    intro i m
    change r.F.left i r.X * _ = 0
    rw [r.silent i m,zero_mul]
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  rintro ⟨_,x,rfl⟩
  have e : pairing (vecMulVec z b) (out r.F (diag r.F r.X (physical r x))) = 0 := by
    rw [physical_read,map_sub,recover _ r.correct,recover _ r.correct,map_sub,
      Radial.P,Radial.X,vecMulVec_mul,vecMulVec_mul,pairing_outer,pairing_outer,
      outer_apply,outer_apply,dotProduct_smul,dotProduct_smul,
      dotProduct_comm r.p z,dotProduct_comm r.x z,j,h,smul_zero,smul_zero,sub_zero]
  rw [r.pair_out] at e
  refine Eq.trans ?_ e
  change (diag r.F r.X (weight r (vecMulVec z b))) ⬝ᵥ physical r x = _
  apply Finset.sum_congr rfl
  intro i _
  exact mul_right_comm (r.F.left i r.X) _ _

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.outside_output
#print axioms Rank41.Radial.Quint.invisible_test

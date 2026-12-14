import QuintUniqueRoot

/-! # Kernels of high-rank members of the anchor pencil -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


variable {h k : V}

def combo (r : Radial 40) (b c : ℂ) := b • entries r.A + c • entries r.N

def rowPair (b c : ℂ) : ℂ × ℂ →ₗ[ℂ] ℂ := b • LinearMap.fst ℂ ℂ ℂ + c • LinearMap.snd ℂ ℂ ℂ

def contrast (b c t : ℂ) : Values →ₗ[ℂ] ℂ :=
  (rowPair b c).comp ((LinearMap.snd ℂ _ _) - t • (LinearMap.fst ℂ _ _))

theorem combo_eq (r : Radial 40) (b c : ℂ) (x z : V) :
    (combo r b c).transpose *ᵥ x ⬝ᵥ z =
    rowPair b c (r.A (vecMulVec x z),r.N (vecMulVec x z)) := by
  change _ = b * r.A (vecMulVec x z) + c * r.N (vecMulVec x z)
  rw [combo,transpose_add,transpose_smul,transpose_smul,add_mulVec,smul_mulVec,
    smul_mulVec,add_dotProduct,smul_dotProduct,smul_dotProduct,read_outer',read_outer']
  rfl

theorem contrast_eq (b c t : ℂ) (x : center r h k) (w : V) :
    (combo r b c).transpose *ᵥ value r h k t x ⬝ᵥ w = contrast b c t (sample r h k w x) := by
  rw [value_eq,mulVec_sub,mulVec_smul,sub_dotProduct,smul_dotProduct,combo_eq,combo_eq]
  rw [contrast,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul]
  rfl

namespace Five
variable (a : Five r s h k)
include a

theorem projection_rank (p : ¬ Fixed r h k) (b c t : ℂ) :
    rk ((combo r b c).transpose.mulVecLin.comp (value r h k t)) ≤ 2 := by
  obtain ⟨_,d⟩ := a.movement p
  exact Pivot.scalar_rank d (contrast b c t) _ a.bound (contrast_eq b c t)

theorem restrict_rank (p : ¬ Fixed r h k) (b c : ℂ) {i}
    (n : ¬ Root r h k (a.t i)) :
    ∃ z : V, z ≠ 0 ∧ (combo r b c).transpose *ᵥ z = 0 ∧ a.u i ⬝ᵥ z = 0 := by
  let T := (combo r b c).transpose.mulVecLin.comp (value r h k (a.t i))
  have q : ¬ Function.Injective T := by
    intro l
    have e : 3 ≤ 2 := (a.dimension.ge.trans (LinearMap.finrank_range_of_inj l).ge).trans
      (a.projection_rank p b c _)
    contradiction
  rw [injective_iff_map_eq_zero] at q
  push Not at q
  obtain ⟨x,m,u⟩ := q
  have nj := not_not.mp (root_iff.not.mp n)
  exact ⟨_,fun j => u (nj (j.trans (map_zero _).symm)),m,
    (a.ordinary_range n).le ⟨x,rfl⟩⟩

theorem two_ordinary (p : ¬ Fixed r h k) (i : Fin 5) :
    ∃ j, j ≠ i ∧ ¬ Root r h k (a.t j) := by
  by_contra! t
  obtain ⟨j,nj⟩ := exists_ne i
  obtain ⟨l,nl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Fin 5)).card < Finset.univ.card by
      rw [Finset.card_univ,Fintype.card_fin];simp [Ne.symm nj])
  have b : l ≠ i ∧ l ≠ j := by simpa using nl.2
  exact b.2 (a.distinct (a.unique_root p (t l b.1) (t j nj)))

end Five

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.combo_eq
#print axioms Rank41.Radial.Quint.Five.restrict_rank
#print axioms Rank41.Radial.Quint.Five.two_ordinary

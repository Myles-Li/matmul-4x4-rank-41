import HorizontalMaximum

/-! # Losing at most the maximal row rank at each section -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


def price (W : Submodule ℂ Mat4) (b : V) := finrank ℂ (W.map (atRow b))

theorem cut_step (W : Submodule ℂ Mat4) (b : V) :
    W ⊓ LinearMap.ker (atRow b) = W ⊓ columnsIn (perp b) := by
  ext M
  rw [Submodule.mem_inf,Submodule.mem_inf,LinearMap.mem_ker,atRow_apply]
  apply and_congr_right
  intro _
  constructor
  · intro h x
    change b ⬝ᵥ (M *ᵥ x) = 0
    rw [dotProduct_mulVec,h,zero_dotProduct]
  intro k
  apply dot_tests
  intro x
  rw [dotProduct_comm,← dotProduct_mulVec]
  exact k x

theorem shrink {D : Submodule ℂ V} {W : Submodule ℂ Mat4} {k : ℕ} (h : ∀ c, price W c ≤ k) (l : W ≤ columnsIn D) (m : B ≤ D) :
    finrank ℂ W + finrank ℂ B * k ≤ finrank ℂ (W ⊓ columnsIn B : Submodule ℂ Mat4) +
      finrank ℂ D * k := by
  by_cases e : D ≤ B
  · have v : W ≤ columnsIn B := fun _ a x => e (l a x)
    rw [inf_eq_left.mpr v,le_antisymm m e]
  obtain ⟨x,a,n⟩ := SetLike.not_le_iff_exists.mp e
  obtain ⟨c,p,q⟩ := separate_vec n
  let E := D ⊓ perp c
  let U := W ⊓ LinearMap.ker (atRow c)
  have d : finrank ℂ E + 1 ≤ finrank ℂ D := by
    apply Submodule.finrank_lt_finrank_of_lt
    exact lt_of_le_not_ge inf_le_left fun k => p ((dotProduct_comm _ _).trans (k a).2)
  have z : B ≤ E := le_inf m (fun v g => (dotProduct_comm _ _).trans (q _ g))
  have u : U ≤ columnsIn E := by
    dsimp only [U]
    rw [cut_step]
    exact fun _ g v => ⟨l g.1 v,g.2 v⟩
  have j := shrink (D := E) (W := U) (k := k) (fun v =>
    (Submodule.finrank_mono (Submodule.map_mono (show U ≤ W from inf_le_left))).trans (h v)) u z
  have t := Submodule.finrank_mono (show U ⊓ columnsIn B ≤ W ⊓ columnsIn B from
    inf_le_inf_right _ inf_le_left)
  have o := Nat.mul_le_mul_right k d
  rw [Nat.add_mul,one_mul] at o
  have f : price W c + finrank ℂ U = finrank ℂ W := Twv.balance W (atRow c)
  have r := h c
  omega
termination_by finrank ℂ D
decreasing_by exact d

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.shrink

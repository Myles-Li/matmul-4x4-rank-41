import HorizontalTest

/-! # A second word forces an extra physical direction -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


variable {v : V} {x y : Words 40}

theorem ratio (h : Tests r v x) (g : ∀ c : ℂ, Tests r v (y - c • x))
    (m : W ≤ firstSlot r) (u : ¬W ≤ vanishOn (perp v)) :
    ¬ W.map (weight r y) ≤ W.map (weight r x) := by
  classical
  intro l
  let A := vanishOn (perp v)
  let hit (M : Mat4) := {i | weight r x M i ≠ 0}
  let fam := {s | ∃ M ∈ W, M ∉ A ∧ hit M = s}
  obtain ⟨M,k,n⟩ := SetLike.not_le_iff_exists.mp u
  obtain ⟨_,⟨M,k,n,rfl⟩,mini⟩ := Set.Finite.exists_minimalFor id fam (Set.toFinite _)
    (show fam.Nonempty from ⟨_,M,k,n,rfl⟩)
  obtain ⟨N,j,e⟩ := l (show weight r y M ∈ W.map (weight r y) from ⟨M,k,rfl⟩)
  have off (i) (a : weight r x M i = 0) : weight r x N i = 0 := by
    rcases mul_eq_zero.mp (show x i * r.F.left i M = 0 from a) with z|z
    · exact mul_eq_zero.mpr (Or.inl z : x i = 0 ∨ r.F.left i N = 0)
    rw [e]
    exact mul_eq_zero.mpr (Or.inr z : y i = 0 ∨ r.F.left i M = 0)
  let c (i) := weight r x N i / weight r x M i
  have drop (i) (a : weight r x M i ≠ 0) : N - c i • M ∈ A := by
    by_contra q
    have s : hit (N - c i • M) ⊆ hit M := by
      intro i' b
      change weight r x M i' ≠ 0
      intro z
      apply b
      rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,off _ z,z,smul_zero,sub_zero]
    have o : hit M ⊆ hit (N - c i • M) := mini ⟨_,W.sub_mem j (W.smul_mem _ k),q,rfl⟩ s
    apply o (show i ∈ hit M from a)
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ a,sub_self]
  obtain ⟨i,a⟩ := Function.ne_iff.mp (show weight r x M ≠ 0 from fun e => n (h _ (m k) e))
  apply n
  apply g (c i) _ (m k)
  rw [weight_apply,map_sub,map_smul,← weight_apply,← weight_apply,← e]
  funext j
  rw [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  by_cases b : weight r x M j = 0
  · rw [off _ b,b,mul_zero,sub_zero]
  have d : c i = c j := by
    by_contra z
    have p := A.sub_mem (drop j b) (drop i a)
    rw [sub_sub_sub_cancel_left,← sub_smul] at p
    exact n ((A.smul_mem_iff (sub_ne_zero.mpr z)).mp p)
  rw [d,div_mul_cancel₀ _ b,sub_self]

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.ratio

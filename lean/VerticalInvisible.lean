import VerticalKernel

/-! # At least one nonzero mixed tensor has zero residual on the kernel -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

theorem null_at (p : d.Intact) {u : r.pairSpace} (a : u ∈ v.space) {M : Mat4}
    (m : M ∈ v.input) (n : v.residual u M ≠ 0) :
    v.space ⊓ LinearMap.ker (v.atMatrix M) ≤ v.invisible := by
  intro w b
  apply v.invisible_iff.mpr
  refine ⟨b.1,fun N k => ?_⟩
  have z := v.joint p a m n b.1
  have c : v.residual u N ∈ ray (v.residual u M) :=
    Seven.line_comparison (v.small p a) ⟨M,m,rfl⟩ n (in_ray _) ⟨N,k,rfl⟩
  obtain ⟨l,t⟩ := Submodule.mem_span_singleton.mp c
  have k' : N-l • M ∈ LinearMap.ker (v.residual u) := by
    rw [LinearMap.mem_ker,map_sub,map_smul,t,sub_self]
  have f := LinearMap.mem_ker.mp (z.1 ⟨v.input.sub_mem k (v.input.smul_mem l m),k'⟩)
  rwa [map_sub,map_smul,← v.at_matrix M,LinearMap.mem_ker.mp b.2,smul_zero,sub_zero] at f

theorem leftover (p : d.Intact) :
    finrank ℂ v.space ≤ finrank ℂ v.invisible + 1 := by
  by_cases l : v.space ≤ v.invisible
  · exact (Submodule.finrank_mono l).trans (Nat.le_add_right _ 1)
  obtain ⟨u,a,b⟩ := SetLike.not_le_iff_exists.mp l
  rw [v.invisible_iff,not_and] at b
  have e := b a
  push Not at e
  obtain ⟨M,m,n⟩ := e
  have k : v.space.map (v.atMatrix M) ≤ v.input.map (v.residual u) := by
    rintro _ ⟨w,h,rfl⟩
    rw [v.at_matrix]
    exact (v.joint p a m n h).2 ⟨M,m,rfl⟩
  have i := (Submodule.finrank_mono k).trans (v.small p a)
  have j := Submodule.finrank_mono (v.null_at p a m n)
  exact (show ∀ a b c d : ℕ, a ≤ 1 → b ≤ c → a+b=d → d ≤ c+1 by
    intros;omega) _ _ _ _ i j (Twv.balance v.space (v.atMatrix M))

theorem nonzero (p : d.Intact) : ∃ u ∈ v.invisible, u ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro k
  have l := v.two.trans (v.leftover p)
  rw [k,finrank_bot] at l
  contradiction

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.leftover
#print axioms Rank41.Ten.Vertical.nonzero

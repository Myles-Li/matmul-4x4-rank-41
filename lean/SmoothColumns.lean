import ChartRanks
import TightProjection

/-! # Varying a rank-one first matrix on fixed support -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open Filter Topology


open Motion
variable {ι : Type} [Fintype ι] (F : Square ℂ ι)

open scoped Classical

noncomputable def maskRows (s : Set ι) : V →ₗ[ℂ] V →ₗ[ℂ] (ι → ℂ) where
  toFun w := LinearMap.pi fun i => if i ∈ s then evalCol (F.left i) w else 0
  map_add' a b := by
    apply LinearMap.ext
    intro u
    funext i
    by_cases h : i ∈ s <;> simp [h,vecMulVec_add]
  map_smul' t v := by
    apply LinearMap.ext
    intro u
    funext i
    by_cases h : i ∈ s <;> simp [h,vecMulVec_smul]

abbrev Smooth (y : V) := MaximalAt (maskRows F) y

variable {F}
theorem Smooth.motion {y : V} (g : Smooth F y) (a w : V) :
    ∃ d : V, ∀ i, F.left i (vecMulVec a y) = 0 →
      F.left i (vecMulVec d y) = F.left i (vecMulVec a w) := by
  let s := {i | F.left i (vecMulVec a y) = 0}
  let L := maskRows F s
  have z : L y a = 0 := by
    funext i
    by_cases h : i ∈ s
    · simpa [L,maskRows,h] using (show F.left i (vecMulVec a y) = 0 from h)
    · simp [L,maskRows,h]
  have m : ∀ᶠ t : ℂ in cofinite, rk (L w - t • L y) ≤ rk (L y) := by
    refine Eventually.of_forall fun t => ?_
    rw [← map_smul,← map_sub]
    exact g _ _
  obtain ⟨d,e⟩ := vary_kernel _ _ m z
  refine ⟨d,fun i hi => ?_⟩
  have h : i ∈ s := hi
  simpa [L,maskRows,h] using congrFun e i

theorem Smooth.output {y : V} (g : Smooth F y) (h : Correct F)
    (ny : ∃ v, y ⬝ᵥ v = 1) {a z : V} (nz : z ≠ 0)
    (D : Submodule ℂ V) (all : ∀ i, F.left i (vecMulVec a y) ≠ 0 → F.output i *ᵥ z ∈ D)
    (w : V) : ∃ d ∈ D, ∀ i, F.left i (vecMulVec a y) = 0 →
      F.left i (vecMulVec d y) = F.left i (vecMulVec a w) := by
  obtain ⟨v,hv⟩ := ny
  obtain ⟨d,hd⟩ := g.motion a w
  refine ⟨d,?_,hd⟩
  have k := col_test h D (M := vecMulVec a y) nz all v
  rw [outer_apply,hv,one_smul] at k
  have m := col_test h D (M := vecMulVec d y - vecMulVec a w) nz (fun i ne =>
    all i (fun e => ne (by rw [map_sub,hd i e,sub_self]))) v
  rw [sub_mulVec,outer_apply,outer_apply,hv,one_smul] at m
  exact (D.sub_mem_iff_left (D.smul_mem _ k)).mp m

end Rank41.Pencil

#print axioms Rank41.Pencil.Smooth.output

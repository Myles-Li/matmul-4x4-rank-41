import HorizontalFlip

/-! # Two row evaluations at a missing fiber -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


theorem Peak.kernel (p : Peak W b) :
    W ⊓ LinearMap.ker (atRow b) ≤ rowsIn (W.map (atRow b)) := by
  intro M m a
  let f (c : V) := (scan c).domRestrict W
  have l : ∀ᶠ z : ℂ in Filter.cofinite, rk (f a - z • f b) ≤ rk (f b) := by
    apply Filter.Eventually.of_forall
    intro z
    have e : f (a - z • b) = f a - z • f b := by
      dsimp only [f];rw [map_sub,map_smul];rfl
    have k := p (a - z • b)
    rw [← LinearMap.range_domRestrict,← LinearMap.range_domRestrict] at k
    rw [← e]
    exact k
  rw [← LinearMap.range_domRestrict]
  exact Motion.vary_kernel (f b) (f a) l (x := ⟨M,m.1⟩) m.2

theorem two_cuts (m : finrank ℂ D = 3) {x : V} (a : x ∈ D) (n : x ≠ 0) :
    ∃ c d, D ⊓ perp c ⊓ perp d ≤ ray x := by
  have r : x ∈ ray x := Submodule.mem_span_singleton_self _
  obtain ⟨y,h,j⟩ := Restriction.away (U := D) (by omega) n
  obtain ⟨c,u,v⟩ := separate_vec j
  have z := section_dim m (b := c) fun k => u ((dotProduct_comm _ _).trans (ann_iff.mp k _ h))
  obtain ⟨y,h,j⟩ := Restriction.away z.ge n
  obtain ⟨d,p,q⟩ := separate_vec j
  refine ⟨c,d,?_⟩
  have g : Section D c ⊓ perp d < Section D c :=
    lt_of_le_not_ge inf_le_left fun l => p ((dotProduct_comm _ _).trans (l h).2)
  have f := Submodule.finrank_lt_finrank_of_lt g
  exact Seven.line_comparison (S := Section D c ⊓ perp d) (by omega)
    ⟨⟨a,(dotProduct_comm _ _).trans (v x r)⟩,(dotProduct_comm _ _).trans (q x r)⟩ n r

theorem joint (m : finrank ℂ D = 3) (l : W ≤ columnsIn D)
    {x : V} (a : x ∈ D) (n : x ≠ 0) (z : finrank ℂ (fiber W x) = 0) :
    ∃ c d, W ⊓ LinearMap.ker (atRow c) ⊓ LinearMap.ker (atRow d) = ⊥ := by
  obtain ⟨c,d,k⟩ := two_cuts m a n
  refine ⟨c,d,?_⟩
  rw [cut_step,cut_step]
  let U := W ⊓ columnsIn (perp c) ⊓ columnsIn (perp d)
  have p := ray_rank U.subtype n (W := W) (fun v => v.property.1.1)
    (fun v w => k ⟨⟨l v.property.1.1 w,v.property.1.2 w⟩,v.property.2 w⟩)
  rw [rk,LinearMap.finrank_range_of_inj U.subtype_injective,z] at p
  exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero p)

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.Peak.kernel
#print axioms Rank41.Ten.Horizontal.two_cuts
#print axioms Rank41.Ten.Horizontal.joint

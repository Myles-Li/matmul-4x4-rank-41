import VerticalMixed

/-! # At least two independent mixed tensors survive the additional equations -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

theorem inside (u : r.pairSpace) : v.mixed u ∈ d.ambient := by
  apply d.ambient_iff.mpr
  refine ⟨fun a => ?_,?_,?_⟩
  · rw [v.mixed_at]
    exact t.sliceSpace.add_mem (t.sliceSpace.add_mem
      (t.sliceSpace.smul_mem _ (Chart.all_base u d.toSystem)) (t.sliceSpace.smul_mem _ v.sx))
      (t.sliceSpace.smul_mem _ v.wx)
  · intro a b
    simp only [shape_eq,v.mixed_at,map_add,map_smul,v.sf,v.wf,smul_zero,add_zero,
      dotProduct_add,dotProduct_smul,smul_eq_mul,rowColumn,LinearMap.comp_apply]
    ring
  intro a b
  simp only [shape_eq,v.mixed_at,map_add,map_smul,v.sj,v.wj,smul_zero,add_zero,
    dotProduct_add,dotProduct_smul,smul_eq_mul,rowColumn,LinearMap.comp_apply]
  ring

def space := t.pool.comap v.mixed

theorem two : 2 ≤ finrank ℂ v.space := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Tensor 40)
  let _ := tensor_finite (n := 40)
  have h : LinearMap.range v.mixed ⊔ t.pool ≤ d.ambient :=
    sup_le (by rintro _ ⟨x,rfl⟩;exact v.inside x) d.ambient_le
  have k := (Submodule.finrank_mono h).trans d.ambient_dim
  have a := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range v.mixed) t.pool
  have j : LinearMap.range v.mixed ⊓ t.pool = v.space.map v.mixed := by
    apply le_antisymm
    · rintro _ ⟨⟨x,rfl⟩,p⟩
      exact ⟨_,p,rfl⟩
    rintro _ ⟨x,p,rfl⟩
    exact ⟨⟨x,rfl⟩,p⟩
  rw [j,mono_dim _ v.mixed_inj,LinearMap.finrank_range_of_inj v.mixed_inj,
    d.dim,d.size] at a
  exact (show ∀ i j : ℕ, i ≤ 12 → i+j=4+10 → 2≤j by intros;omega) _ _ k a

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.two

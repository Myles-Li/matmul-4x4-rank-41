import SevenMove
import SevenCenter

/-! # The top cubic and its four independent translates -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Net
variable (g : Net C y)

include g in
theorem kernel_eq : finrank ℂ (center C y) = 1 ∧ atPoint (cubic C) y = C := by
  have e := balance (cubic C) (LinearMap.applyₗ y)
  change finrank ℂ (atPoint (cubic C) y) + finrank ℂ (center C y) = _ at e
  rw [g.eight.1] at e
  have l : atPoint (cubic C) y ≤ C := by rintro _ ⟨u,h,rfl⟩; exact h.1 _
  have k := (Submodule.finrank_mono l).trans g.dim.le
  have d := center_dim g
  exact ⟨by omega,Submodule.eq_of_le_of_finrank_le l (by rw [g.dim]; omega)⟩

include g in
theorem top_form : ∃ z : cubic C, z.val y = 0 ∧ z.val ≠ 0 := by
  have z := g.kernel_eq.1
  obtain ⟨v,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show center C y ≠ ⊥ by intro e; rw [e,finrank_bot] at z; contradiction)
  exact ⟨⟨v,m.1⟩,m.2,n⟩

include g in
theorem only_radial {z : cubic C} (h : z.val y = 0) (n : z.val ≠ 0) :
    LinearMap.ker z.val = ray y := by
  have d := z.val.finrank_range_add_finrank_ker
  rw [center_surjective g ⟨z.property,h⟩ n,g.local_dim,dimV] at d
  exact (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
    (by rw [show finrank ℂ (ray y) = 1 from finrank_span_singleton g.ny];omega)).symm

theorem four {z : cubic C} (h : z.val y = 0) (n : z.val ≠ 0) :
    Function.Injective (g.move.flip z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a e
  have f : a ∈ LinearMap.ker z.val := by
    change z.val a = 0
    rw [← g.read,show g.move a z = 0 from e]
    rfl
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp ((g.only_radial h n).le f)
  change g.move (t • y) z = 0 at e
  rw [map_smul,LinearMap.smul_apply,g.unit] at e
  have k : t = 0 := (smul_eq_zero.mp e).resolve_right (fun m => n (congrArg Subtype.val m))
  rw [k,zero_smul]

end Net

end Rank41.Seven

#print axioms Rank41.Seven.Net.kernel_eq
#print axioms Rank41.Seven.Net.four

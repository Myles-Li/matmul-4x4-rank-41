import PlainContain

/-! # The three-dimensional pencil of uncorrected tensors -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


variable {E U : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

namespace Pencil2
variable (C : E →ₗ[ℂ] U →ₗ[ℂ] V)

theorem size (p : finrank ℂ E = 2) (d : 3 ≤ finrank ℂ U)
    (i : ∀ e : E, e ≠ 0 → Function.Injective (C e)) : Pair C := by
  refine ⟨p,le_antisymm ?_ d,i⟩
  by_contra! h
  let : Nontrivial E := finrank_pos_iff.mp (show 0 < finrank ℂ E by rw [p];decide)
  obtain ⟨e,ne⟩ := exists_ne (0 : E)
  obtain ⟨f,k⟩ : ∃ f : E, f ∉ Submodule.span ℂ {e} := by
    by_contra! z
    have g : Submodule.span ℂ {e} = ⊤ := top_unique fun x _ => z x
    have v := finrank_span_singleton (K := ℂ) ne
    rw [g,finrank_top,p] at v
    contradiction
  rcases singular_member (C e) (C f) ((by decide : 0 < 3).trans h)
    (by rw [dimV]; exact h) with ⟨x,n,g⟩|⟨a,x,n,g⟩
  · exact n (i _ ne (g.trans (map_zero _).symm))
  have w : f - a • e ≠ 0 := sub_ne_zero.mpr (fun b => k (Submodule.mem_span_singleton.mpr ⟨a,b.symm⟩))
  exact n (i _ w (by rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,g,sub_self,map_zero]))

end Pencil2

namespace Frame
variable (t : Frame r)

local instance (t : Frame r) : AddCommGroup t.blank :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance (t : Frame r) : AddCommGroup t.nullRows :=
  Module.addCommMonoidToAddCommGroup ℂ


theorem pair2 (no : NoColumn r) (d : finrank ℂ t.nullRows = 2) (h : 3 ≤ finrank ℂ t.blank) :
    Pencil2.Pair t.readColumn := by
  let : FiniteDimensional ℂ t.blank := Module.finite_of_finrank_pos ((by decide : 0 < 3).trans_le h)
  have m : finrank ℂ t.Coords = 2 := by
    change finrank ℂ (t.nullRows →ₗ[ℂ] ℂ) = 2
    rw [finrank_linearMap,finrank_self,mul_one,d]
  apply Pencil2.size _ m h
  intro e n
  apply (injective_iff_map_eq_zero _).mpr
  intro T z
  by_contra u
  have l : LinearMap.range (t.pieces T) = ⊤ :=
    Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,d]; exact t.pieces_rank no u)
  apply n
  apply LinearMap.ext
  intro v
  obtain ⟨b,rfl⟩ := LinearMap.range_eq_top.mp l v
  rw [← t.column_dot,z,dotProduct_zero]
  rfl

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.pair2

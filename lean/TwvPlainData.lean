import TwvInspect

/-! # Extracting the coefficients of an uncorrected tensor -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}

namespace Frame
variable (t : Frame r)

theorem plain_hit (T : t.blank) (c : V) : ∃ u : t.nullRows, t.base u.val = T.val c := by
  obtain ⟨u,m,h⟩ := ((t.blank_iff _).mp T.property).2 c
  exact ⟨⟨u,m⟩,h⟩

def part (T : t.blank) (c : V) := (t.plain_hit T c).choose

theorem part_eq (T : t.blank) (c : V) : t.base (t.part T c).val = T.val c :=
  (t.plain_hit T c).choose_spec

def pieces : t.blank →ₗ[ℂ] V →ₗ[ℂ] t.nullRows where
  toFun T :=
    { toFun := t.part T
      map_add' := fun x y => Subtype.ext (t.base_inj (by
        change t.base (t.part T (x+y)).val = t.base ((t.part T x).val + (t.part T y).val)
        rw [map_add,part_eq,part_eq,part_eq,map_add]))
      map_smul' := fun l x => Subtype.ext (t.base_inj (by
        change t.base (t.part T (l • x)).val = t.base (l • (t.part T x).val)
        rw [map_smul,part_eq,part_eq,map_smul])) }
  map_add' T S := by
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    apply t.base_inj
    change t.base (t.part (T + S) c).val = t.base ((t.part T c).val + (t.part S c).val)
    rw [map_add,part_eq,part_eq,part_eq]
    rfl
  map_smul' l T := by
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    apply t.base_inj
    change t.base (t.part (l • T) c).val = t.base (l • (t.part T c).val)
    rw [map_smul,part_eq,part_eq]
    rfl

theorem piece_base (T : t.blank) (c : V) : t.base (t.pieces T c).val = T.val c :=
  t.part_eq _ _

theorem compatible_blank (T : t.blank) : Compatible r.F r.i r.j T.val :=
  ((t.pool_iff _).mp ((t.blank_iff _).mp T.property).1).1

theorem plain_blank (T : t.blank) (c : V) : Plain r.F r.i r.j (T.val c) := by
  rw [← t.piece_base]
  exact (t.plain_iff _).mpr ((t.null_iff _).mp (t.pieces T c).property)

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.piece_base
#print axioms Rank41.Twv.Frame.plain_blank

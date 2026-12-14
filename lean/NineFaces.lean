import NineCorners

/-! # The four-dimensional space of values on the section -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


theorem sym_vanish {C : End ℂ V} (h : Sym C) (k : ∀ c, c ⬝ᵥ C c = 0) : C = 0 := by
  apply LinearMap.ext
  intro c
  apply dot_tests
  intro b
  have a := k (b+c)
  rw [map_add,add_dotProduct,dotProduct_add,dotProduct_add,k,k,h c b] at a
  linear_combination a / 2

theorem strict_dim {X : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    {S U : Submodule ℂ X} (u : S < U) : finrank ℂ S < finrank ℂ U := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  exact Submodule.finrank_lt_finrank_of_lt u

abbrev sheet (t : Twv.Frame r) :=
  (t.sliceSpace ⊓ LinearMap.ker (pulse 40 (axis0 r)) : Submodule ℂ (Datum 40))

theorem on_sheet {T : Tensor 40} (h : T ∈ layer t) (c : V) : T c ∈ sheet t := by
  obtain ⟨p,l⟩ := (t.pool_iff _).mp h.1
  refine ⟨l c,?_⟩
  change pulse 40 (axis0 r) (T c) = 0
  rw [p.switch,show T (axis0 r) = 0 from h.2,map_zero]

theorem faces_le : faces t ≤ sheet t := by
  rintro _ ⟨T,h,rfl⟩
  exact on_sheet h _

namespace Section
variable (d : Section r s t) (k : RegularAt r.F r.y)
include d

theorem sheet_dim : finrank ℂ (sheet t) ≤ 4 := by
  obtain ⟨f,p⟩ := d.display
  obtain ⟨v,a⟩ := normalized_dot d.silent.1
  obtain ⟨u,h,rfl⟩ := p.2.1.ge (show v ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)
  have j := strict_dim (show sheet t < t.sliceSpace from lt_of_le_of_ne inf_le_left (by
    intro e
    have z : u ∈ sheet t := e.ge h
    rw [signal_dot,show pulse 40 (axis0 r) u = 0 from z.2,map_zero] at a
    exact zero_ne_one a))
  rw [t.dim_slice d.chart.chosen.two d.chart.slots.2.2,← t.dim_piece,d.loss,d.live] at j
  exact Nat.le_of_lt_succ j

include k

theorem strict_wall : wall t < faces t := by
  apply lt_of_le_of_ne inf_le_left
  intro e
  obtain ⟨f,p⟩ := d.display
  have l : finrank ℂ (r.onPlane s.p) = 2 := by
    rw [← plane_eq d.chart.toMirror d.silent];exact d.two
  obtain ⟨u,h,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show r.onPlane s.p ≠ ⊥ by intro z;rw [z,finrank_bot] at l;contradiction)
  have j : shape 40 f (t.field u) = 0 := by
    apply sym_vanish (symmetric _ (t.field_ok d.chart.chosen.two _))
    intro c
    obtain ⟨U,m,a,b⟩ := d.lifts k h c
    have z : U c ∈ wall t := e.ge b
    rw [shape_eq,signal_dot,← a,((t.pool_iff _).mp m.1).1.switch,
      show pulse 40 r.y (U c) = 0 from z.2,map_zero]
  have g := p.2.2.2.2 _ (d.has_field u) j
  apply n
  apply t.base_inj
  rw [← t.field_b,g,LinearMap.zero_apply,map_zero]

theorem face_dim : finrank ℂ (faces t) = 4 := by
  let _ := sub_finite (sheet t)
  have j := strict_dim (d.strict_wall k)
  have a := d.corners k
  have b := (Submodule.finrank_mono (faces_le (t := t))).trans d.sheet_dim
  omega

theorem face_eq : faces t = sheet t := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  exact Submodule.eq_of_le_of_finrank_le faces_le (by rw [d.face_dim k];exact d.sheet_dim)

end Section

end Rank41.Nine

#print axioms Rank41.Nine.Section.face_dim
#print axioms Rank41.Nine.Section.face_eq

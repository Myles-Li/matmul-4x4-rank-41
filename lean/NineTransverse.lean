import NineGenerate
import NineCyclic

/-! # Commuting operators for the restricted tensors -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


local instance layerGroup (t : Twv.Frame r) : AddCommGroup ↥(layer t) :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance layerFinite (t : Twv.Frame r) : Module.Finite ℂ ↥(layer t) := by
  let _ := tensor_finite (n := 40)
  exact sub_finite (layer t)

namespace Section
variable (d : Section r s t) (k : RegularAt r.F r.y)
include d

theorem free {T : layer t} (y : value t r.y T = 0) (n : T ≠ 0)
    (a b : ℂ) (e : a • value t s.d T + b • value t s.e T = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨u,h,f⟩ := (d.rim_iff _).mp ⟨T.property,y⟩
  have l : (⟨u,h⟩ : r.onPlane s.p) ≠ 0 := by
    intro z
    apply n
    apply Subtype.ext
    rw [← f]
    apply LinearMap.ext
    intro c
    rw [t.field_eq,show u = 0 from congrArg Subtype.val z,map_zero,map_zero]
    rfl
  apply separated d.chart.toMirror t d.chart.no l
  apply Subtype.ext
  apply t.base_inj
  change t.base (a • t.A s.d u + b • t.A s.e u) = t.base 0
  rw [map_add,map_smul,map_smul,map_zero,← t.field_eq,← t.field_eq,f]
  exact e

include k

theorem slides : Slides (Y := ↥(layer t)) (S := Datum 40)
    (value t r.y) (value t s.d) (value t s.e) (wall t) := by
  have l (T : layer t) (v : V) : T.val v ∈ faces t :=
    (d.face_eq k).ge (on_sheet T.property v)
  refine ⟨?_,?_,fun x => ?_,?_,fun _ => d.free,d.generate k⟩
  · have h := balance ⊤ (value t r.y)
    rw [Submodule.map_top,top_inf_eq,finrank_top,value_range,d.face_dim k,d.layer_dim k] at h
    exact Nat.add_left_cancel h
  · have a := strict_dim (d.strict_wall k)
    rw [d.face_dim k] at a
    exact le_antisymm (Nat.le_of_lt_succ a) (d.corners k)
  · rw [value_range]
    exact ⟨l _ _,l _ _⟩
  intro x u v a b
  have p (w : layer t) := ((t.pool_iff _).mp w.property.1).1
  change u.val r.y = x.val s.d at a
  change v.val r.y = x.val s.e at b
  refine ⟨?_,?_⟩
  · change u.val s.e - v.val s.d ∈ faces t
    rw [datum_sub]
    exact (faces t).add_mem (l _ _) ((faces t).smul_mem _ (l _ _))
  change pulse 40 r.y (u.val s.e - v.val s.d) = 0
  rw [datum_sub,map_add,map_smul,(p u).switch,(p v).switch,a,b,(p x).switch,cancel_scalar]

theorem acts : ∃ A B : End ℂ (extendSpace ↥(layer t)),
    (∀ x, (A x).1.val r.y = x.1.val s.d) ∧ (∀ x, (B x).1.val r.y = x.1.val s.e) ∧
    Generates A B (start ↥(layer t)) ∧ ∀ x, A (B x) = B (A x) :=
  (d.slides k).operators

end Section

end Rank41.Nine

#print axioms Rank41.Nine.Section.slides
#print axioms Rank41.Nine.Section.acts

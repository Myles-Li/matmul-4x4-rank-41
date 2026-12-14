import NineBasis

/-! # The kernel generates the restricted system -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


abbrev value (t : Twv.Frame r) := (layer t).subtype.flip

theorem value_range : LinearMap.range (value t r.y) = faces t := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,x.property,rfl⟩
  rintro _ ⟨x,h,rfl⟩
  exact ⟨⟨_,h⟩,rfl⟩

theorem full_preimage {X Y : Type} [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] (L : X →ₗ[ℂ] Y)
    {U : Submodule ℂ X} (a : LinearMap.ker L ≤ U) {x : X} (h : L x ∈ U.map L) : x ∈ U := by
  obtain ⟨b,m,e⟩ := h
  have g : x + (-1:ℂ) • b ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker,map_add,map_smul,e,cancel_scalar]
  simpa only [sum_scalar] using U.add_mem (a g) m

namespace Section
variable (d : Section r s t) (k : RegularAt r.F r.y)
include d k

theorem generate (U : Submodule ℂ (layer t)) (z : LinearMap.ker (value t r.y) ≤ U)
    (h : ∀ x ∈ U, value t s.d x ∈ U.map (value t r.y) ∧ value t s.e x ∈ U.map (value t r.y))
    (b : wall t ≤ U.map (value t r.y)) : U = ⊤ := by
  let R := U.map (value t r.y)
  have all (T : Tensor 40) (a : T ∈ layer t) (l : T r.y ∈ R) (c : V) : T c ∈ R := by
    have p := h ⟨T,a⟩ (full_preimage (value t r.y) z l)
    rw [d.decompose a c]
    exact R.add_mem (R.add_mem (R.smul_mem _ l) (R.smul_mem _ p.1)) (R.smul_mem _ p.2)
  have strict : wall t < R := by
    apply lt_of_le_of_ne b
    intro e
    obtain ⟨f,p⟩ := d.display
    have l : finrank ℂ (r.onPlane s.p) = 2 := by
      rw [← plane_eq d.chart.toMirror d.silent];exact d.two
    obtain ⟨u,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show r.onPlane s.p ≠ ⊥ by intro i;rw [i,finrank_bot] at l;contradiction)
    have j : shape 40 f (t.field u) = 0 := by
      apply sym_vanish (symmetric _ (t.field_ok d.chart.chosen.two _))
      intro c
      obtain ⟨T,a,o,_⟩ := d.lifts k m c
      have l : T r.y ∈ R := by
        rw [o];exact all _ (d.core m) (by rw [t.field_y];exact R.zero_mem) _
      have w : T c ∈ wall t := e.ge (all _ a l c)
      rw [shape_eq,signal_dot,← o,((t.pool_iff _).mp a.1).1.switch,
        show pulse 40 r.y (T c) = 0 from w.2,map_zero]
    have g := p.2.2.2.2 _ (d.has_field u) j
    apply n
    apply t.base_inj
    rw [← t.field_b,g,LinearMap.zero_apply,map_zero]
  have eq : R = faces t := by
    let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
    apply Submodule.eq_of_le_of_finrank_le
    · rw [← value_range]
      rintro _ ⟨x,_,rfl⟩
      exact ⟨x,rfl⟩
    rw [d.face_dim k]
    exact lt_of_le_of_lt (d.corners k) (strict_dim strict)
  apply top_unique
  intro x _
  exact full_preimage (value t r.y) z (x := x) (eq.ge ⟨_,x.property,rfl⟩)

end Section

end Rank41.Nine

#print axioms Rank41.Nine.Section.generate

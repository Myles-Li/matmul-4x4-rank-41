import TenEncoding

/-! # A small scalar projection leaves seven symmetric tensors -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {f j : TestForm}

def cut (t : Twv.Frame r) (f : TestForm) :=
  t.pool ⊓ LinearMap.ker (shape 40 f)

def muted (t : Twv.Frame r) (f : TestForm) :=
  t.sliceSpace ⊓ LinearMap.ker (signal 40 f)

def Audible (t : Twv.Frame r) (f : TestForm) := ∃ w ∈ t.live, f w ≠ 0

theorem cut_at {T : Tensor 40} (h : T ∈ cut t f) (a : V) : T a ∈ muted t f :=
  ⟨((t.pool_iff _).mp h.1).2 a,LinearMap.congr_fun
    (show shape 40 f T = 0 from h.2) a⟩

namespace System
variable (g : System t)
include g

theorem edge_cut (h : Audible t f) :
    finrank ℂ (cut t f ⊓ LinearMap.ker (LinearMap.applyₗ r.y) : Submodule ℂ (Tensor 40)) ≤ 3 := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  let _ := tensor_finite (n := 40)
  have s : cut t f ⊓ LinearMap.ker (LinearMap.applyₗ r.y) < t.edge := by
    apply lt_of_le_of_ne (inf_le_inf_right _ inf_le_left)
    intro eq
    obtain ⟨w,m,n⟩ := h
    obtain ⟨u,p,rfl⟩ := t.piece_map.ge m
    have a : t.field u ∈ t.edge := (t.edge_iff g.two g.closed _).mpr ⟨_,p,rfl⟩
    change cut t f ⊓ LinearMap.ker (LinearMap.applyₗ r.y) = t.edge at eq
    rw [← eq] at a
    have z := (cut_at a.1 t.b).2
    change signal 40 f (t.field u t.b) = 0 at z
    apply n
    rw [t.field_b] at z
    have e := signal_dot f (t.base u) t.b
    rwa [z,dotProduct_zero,pulse_base,t.normalized,eq_comm] at e
  have l := Submodule.finrank_lt_finrank_of_lt s
  rw [t.dim_edge g.two g.closed,← t.dim_piece,g.live,g.loss] at l
  omega

theorem low_cut (h : Audible t f) (k : finrank ℂ (t.sliceSpace.map (signal 40 f)) ≤ 2) :
    finrank ℂ (cut t f) = 7 ∧ finrank ℂ (atPoint (cut t f) r.y) = 4 := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  let _ := tensor_finite (n := 40)
  have l := g.edge_cut h
  have v := balance t.pool (shape 40 f)
  rw [g.size] at v
  have d : finrank ℂ (t.pool.map (shape 40 f)) ≤ 3 := t.bound_shape f 2 k
  have a := balance (cut t f) (LinearMap.applyₗ r.y)
  have b := t.dim_slice g.two g.wide
  rw [← t.dim_piece,g.live,g.loss] at b
  have u := t.bound_shape f _ le_rfl
  have m' : (cut t f).map (LinearMap.applyₗ r.y) ≤ muted t f := by
    rintro _ ⟨T,p,rfl⟩
    exact cut_at p _
  have lim := Submodule.finrank_mono m'
  have row := balance t.sliceSpace (signal 40 f)
  unfold muted at lim
  unfold atPoint
  unfold cut at *
  generalize finrank ℂ (t.sliceSpace.map (signal 40 f)) = j at *
  interval_cases j <;> simp only [triangle] at u <;> omega

end System

end Rank41.Ten

#print axioms Rank41.Ten.System.edge_cut
#print axioms Rank41.Ten.System.low_cut

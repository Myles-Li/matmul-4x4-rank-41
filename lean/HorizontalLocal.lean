import HorizontalNine

/-! # From a local tensor to a word on the selected section -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


variable {v : V} {T : Tensor 40} {x : Words 40}

def Realizes (r : Radial 40) (W : Submodule ℂ Mat4) (T : Tensor 40) :=
  ∀ M ∈ firstSlot r, (∀ u, T (vecMul u M) = 0) → blocks r.F M T ∈ W

def Here (t : Twv.Frame r) (v b : V) :=
  t.pool ⊓ LinearMap.ker (LinearMap.applyₗ v) ⊓ LinearMap.ker (LinearMap.applyₗ b)

theorem here_iff : T ∈ Here t v b ↔ T ∈ t.pool ∧ T v = 0 ∧ T b = 0 :=
  ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

theorem Chosen.word (k : Chosen d v b) (a : T ∈ Here t v b) (n : T ≠ 0)
    (q : Carries r.F r.i r.j T x) : Tests r v x ∧ ∀ W, Realizes r W T → Row r v b W x := by
  obtain ⟨p,g,h⟩ := here_iff.mp a
  obtain ⟨z,e⟩ := d.coefficients.surjective ⟨T,p⟩
  have l : d.term z = T := congrArg Subtype.val e
  subst T
  have o : z ≠ 0 := by intro m;rw [m,map_zero] at n;exact n rfl
  refine ⟨k.tests o h g q,fun W j M m => ?_⟩
  have i : ∀ u, d.term z (vecMul u M) = 0 := by
    rw [d.annihilates,k.plane o h g]
    exact vanishOn_iff.mp m.1
  have y := d.columns z M
  rw [k.plane o h g] at y
  exact ⟨_,⟨j _ m.2 i,fun x => (y x).2⟩,(weight_apply _ _).trans (word_eq m.2 q i)⟩

open Filter in
theorem general_weight (x y : Words 40) : ∃ c : ℂ, ∀ i, (x + c • y) i = 0 → y i = 0 := by
  apply Eventually.exists (f := cofinite)
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_cofinite_ne (-x i / y i)] with c h
  intro m
  by_contra q
  apply h
  exact (eq_div_iff q).mpr (eq_neg_of_add_eq_zero_right m)

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.Chosen.word
#print axioms Rank41.Ten.Horizontal.general_weight

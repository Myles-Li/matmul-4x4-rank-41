import VerticalIntersection

/-! # Proportional products have the same factor kernel after restriction -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Vertical.Witness
variable {v : Vertical d} (w : v.Witness)


def lit (B : Submodule ℂ V) (i : Fin 40) := ∃ a ∈ B, w.values a i ≠ 0

def thin (B : Submodule ℂ V) := ∃ S : Submodule ℂ (Words 40), finrank ℂ S ≤ 1 ∧
  ∀ x ∈ B, w.values x ∈ S

theorem line_zero {B : Submodule ℂ V} (h : w.thin B) {i : Fin 40} (n : w.lit B i)
    {a b : V} (x : a ∈ B) (y : b ∈ B) (e : w.values a i = w.values b i) :
    w.values a = w.values b := by
  obtain ⟨S,k,l⟩ := h
  obtain ⟨c,m,p⟩ := n
  by_contra q
  have z : S ≤ LinearMap.ker (LinearMap.proj i : Words 40 →ₗ[ℂ] ℂ) :=
    Seven.line_comparison k (S.sub_mem (l _ x) (l _ y)) (sub_ne_zero.mpr q) (sub_eq_zero.mpr e)
  exact p (z (l _ m))

theorem restricted_le {B : Submodule ℂ V} (h : w.thin B) {i j : Fin 40}
    (u : w.lit B i) (v' : w.lit B j) : B ⊓ w.axis i ≤ B ⊓ w.axis j := by
  obtain ⟨a,k,n⟩ := v'
  intro x m
  have e := w.line_zero h u (B.add_mem k m.1) k (w.shift m.2 a).1
  have l := w.line_zero h u m.1 B.zero_mem ((w.shift m.2 a).2.trans (by simp [values]))
  have g := congrFun e j
  have f := congrFun l j
  simp only [values,map_zero,mul_zero,map_add] at n g f
  obtain ⟨p,q⟩ := mul_ne_zero_iff.mp n
  refine ⟨m.1,w.axis_iff.mpr ?_⟩
  rcases mul_eq_zero.mp f with z | z
  · rw [z,add_zero,mul_add,add_eq_left] at g
    exact ⟨z,(mul_eq_zero.mp g).resolve_left p⟩
  rw [z,add_zero,add_mul,add_eq_left] at g
  exact ⟨(mul_eq_zero.mp g).resolve_right q,z⟩

end Vertical.Witness
end Rank41.Ten

#print axioms Rank41.Ten.Vertical.Witness.restricted_le

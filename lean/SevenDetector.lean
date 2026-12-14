import SevenSingle

/-! # Physical inputs detected by the eigenline -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y} {v : V}

namespace Rows
variable (w : Rows r m)

theorem detector {i : Fin 40} (a : i ∉ r.I)
    {u : V} (j : u ∈ w.output v) (n : r.F.right i (vecMulVec v u) ≠ 0) :
    ∃ z, m.action.Eigen v (w.channels i z) ∧ w.channels i z ≠ 0 := by
  obtain ⟨h,⟨⟨f,mf,rfl⟩,p⟩,rfl⟩ := j
  let l : X →ₗ[ℂ] ℂ := (r.F.left i).comp ((firstSlot r).subtype.comp f)
  have eq (x : X) : l (w.channels i x) = r.F.right i (vecMulVec v (w.p f x)) := by
    change r.F.left i (f (w.channels i x)).val = _
    rw [w.formula i a f mf,m.outer_eval p]
  apply m.carries_eigen (w.central i) l _ (a := m.z) (by rw [eq];exact n)
  intro k x
  rw [eq,eq,p k x,vecMulVec_smul,map_smul,smul_eq_mul]

theorem missing_kills {x : X} (hx : m.action.Eigen v x) (n : x ≠ 0) :
    ∀ M ∈ w.missing x, ∀ u ∈ w.output v, send r.F M (vecMulVec v u) = 0 := by
  rintro _ ⟨f,⟨mf,z⟩,rfl⟩ u j
  funext i
  change r.F.left i (f x).val * r.F.right i (vecMulVec v u) = 0
  by_cases a : i ∈ r.I
  · have b := first_iff.mp (f x).property
    rw [w.cov _ b.1 b.2 _ (r.silent _ a),zero_mul]
  by_cases b : r.F.right i (vecMulVec v u) = 0
  · rw [b,mul_zero]
  obtain ⟨c,e,h⟩ := w.detector a j b
  obtain ⟨t,ht⟩ := m.line_eigen hx n e
  have nt : t ≠ 0 := by intro z;rw [z,zero_smul] at ht;exact h ht
  have y := w.formula i a f mf c
  have zero : m.assembled (w.p f) c = 0 := by
    rw [LinearMap.mem_ker.mp z];rfl
  rw [zero,map_zero,ht,map_smul,Submodule.coe_smul,map_smul] at y
  exact mul_eq_zero.mpr (Or.inl ((mul_eq_zero.mp y).resolve_left nt))

theorem bound {x : X} (hx : m.action.Eigen v x) (n : x ≠ 0)
    (h : 10 ≤ finrank ℂ (w.missing x) + finrank ℂ (w.fiber v)) :
    finrank ℂ (w.fiber v) ≤ 1 := by
  by_contra! a
  have nv : v ≠ 0 := by
    have t := m.eigen_at hx y
    intro e
    rw [m.unit,e,dotProduct_zero,zero_smul] at t
    exact n t
  rw [← w.output_dim] at a h
  exact (Nat.not_lt_of_ge h) (physical_rows r.correct (by decide) nv a (w.missing_kills hx n))

end Rows

end Rank41.Seven

#print axioms Rank41.Seven.Rows.bound
#print axioms Rank41.Seven.Rows.detector

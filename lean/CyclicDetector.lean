import CyclicSingle

/-! # Detection of the dual eigenline -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

variable {r : Radial 40} {m : Model X y} {v : V}

namespace Rows
variable (w : Rows r m)

theorem detector {i : Fin 40} (a : i ∉ r.I)
    {u : V} (j : u ∈ w.output v) (n : r.F.right i (vecMulVec v u) ≠ 0) :
    ∃ z, m.dual.action.Eigen v (w.channels i z) ∧ w.channels i z ≠ 0 := by
  obtain ⟨h,⟨⟨f,mf,rfl⟩,p⟩,rfl⟩ := j
  let l : Dual ℂ (Dual ℂ X) := (r.F.left i).comp ((firstSlot r).subtype.comp f)
  have eq (x : X) : l (w.channels i x) = r.F.right i (vecMulVec v (w.p f x)) := by
    change r.F.left i (f (w.channels i x)).val = _
    rw [w.formula i a f mf,m.outer_eval p]
  obtain ⟨z,h⟩ := m.transfer (w.central i) l
  refine ⟨z,?_,?_⟩
  · rw [h]
    intro k
    apply LinearMap.ext
    intro x
    change l (w.channels i (m.action.op k x)) = v k • l (w.channels i x)
    rw [eq,eq,p k x,vecMulVec_smul,map_smul]
  rw [h]
  intro e
  apply n
  exact (eq m.z).symm.trans (LinearMap.congr_fun e m.z)

theorem missing_kills {x : Dual ℂ X} (hx : m.dual.action.Eigen v x) (n : x ≠ 0) :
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

theorem bound {x : Dual ℂ X} (hx : m.dual.action.Eigen v x) (n : x ≠ 0)
    (h : 10 ≤ finrank ℂ (w.missing x) + finrank ℂ (w.fiber v)) :
    finrank ℂ (w.fiber v) ≤ 1 := by
  by_contra! a
  have nv : v ≠ 0 := by
    have t := m.dual.eigen_at hx y
    intro e
    rw [m.dual.unit,e,dotProduct_zero,zero_smul] at t
    exact n t
  rw [← w.output_dim] at a h
  exact (Nat.not_lt_of_ge h) (physical_rows r.correct (by decide) nv a (w.missing_kills hx n))

end Rows

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Rows.bound

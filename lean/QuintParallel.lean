import QuintSupport

/-! # A distinguished group when the remaining row pair is proportional -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


structure Parallel (r s : Radial 40) (μ : ℂ) (v : V) : Prop extends Case r s where
  nv : v ≠ 0
  hyper : r.H = perp v
  tied : ∀ u ∈ r.H, (u,μ • u) ∈ r.E

theorem Case.parallel (a : Case r s) {h k : V} (e : (h,k) ∈ r.E) (n : h ∉ r.W)
    {μ : ℂ} (l : k - μ • h ∈ r.W) : ∃ v, Parallel r s μ v := by
  obtain ⟨v,m,t⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show ann r.H ≠ ⊥ by
    intro q
    have d := ann_dim r.H
    rw [a.three,q,finrank_bot] at d
    contradiction)
  have u : r.H = perp v := Submodule.eq_of_le_of_finrank_le (fun _ b => ann_iff.mp m _ b)
    (by rw [perp_dim t,a.three])
  refine ⟨v,a,t,u,?_⟩
  have b : (h,μ • h) ∈ r.E := by
    have g := r.E.sub_mem e (r.mem_W.mp l)
    simpa using g
  have f : r.W ⊔ ray h = r.H := by
    have i : r.W < r.W ⊔ ray h := lt_of_le_of_ne le_sup_left
      (fun t => n (t.ge (Submodule.mem_sup_right (in_ray h))))
    have q := Submodule.finrank_lt_finrank_of_lt i
    rw [a.counts.1] at q
    apply Submodule.eq_of_le_of_finrank_le (sup_le a.sub
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ((r.H_mem _).mpr ⟨_,e⟩)))
    rw [a.three]
    exact q
  have g : r.W ⊔ ray h ≤ r.diagonal μ := by
    refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem h (r.diagonal μ)).mpr b)
    intro w m
    have j := r.E.add_mem (a.horizontal m) (r.mem_W.mp (r.W.smul_mem μ m))
    simpa [mem_diagonal] using j
  exact fun _ m => g (f.ge m)

namespace Parallel
variable {μ : ℂ} {v : V} (a : Parallel r s μ v)
include a

theorem gap_line :
    LinearMap.range (r.trim r.firstPanel μ) = Column.rowLine v := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨C,rfl⟩
    obtain ⟨y,h⟩ := normalized_dot a.nv
    apply show ∀ M : Mat4, restrictY v M = 0 → M ∈ Column.rowLine v from by
      intro M m
      rw [recover_outer h m]
      exact Column.rowLine_mem _ _
    apply LinearMap.ext
    intro u
    change (r.nextTest C.val - μ • C.val) *ᵥ u.val = 0
    rw [sub_mulVec,smul_mulVec,r.test_eval a.front.cov C.property
      (a.tied u.val (a.hyper.ge u.property)),mulVec_smul,sub_self]
  rw [Column.line_dim a.nv]
  exact a.gap μ

theorem double : finrank ℂ (r.nodes μ) = 2 := by
  have h : (LinearMap.ker (r.trim r.firstPanel μ)).map r.firstPanel.subtype ≤ r.nodes μ := by
    rintro _ ⟨C,m,rfl⟩
    exact r.eigen_node le_rfl C.property (sub_eq_zero.mp m)
  have t := Submodule.finrank_mono h
  rw [Submodule.finrank_map_subtype_eq] at t
  have k := (r.trim r.firstPanel μ).finrank_range_add_finrank_ker
  rw [a.gap_line,Column.line_dim a.nv,a.counts.2.2.2.2] at k
  exact le_antisymm (a.group_size μ) (by omega)

theorem absent_row {i : Fin 40} (m : i ∈ r.cohort μ) : r.F.output i *ᵥ v = 0 := by
  obtain ⟨n,h⟩ := r.cohort_mem.mp m
  apply dot_tests
  intro z
  obtain ⟨C,j⟩ := a.gap_line.ge (Column.rowLine_mem z v)
  rw [← pairing_outer,← j]
  change pairing _ (r.nextTest C.val - μ • C.val) = 0
  rw [map_sub,map_smul,r.test_ratio C.property n,h,smul_eq_mul,sub_self]

end Parallel

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.parallel
#print axioms Rank41.Radial.Quint.Parallel.double
#print axioms Rank41.Radial.Quint.Parallel.absent_row

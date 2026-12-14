import QuintParallel

/-! # All other diagonal groups use a single row -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}


theorem node_action {C : Mat4} {t : ℂ} (m : C ∈ r.nodes t) :
    r.nextTest C = t • C := by
  apply sub_eq_zero.mp
  by_contra k
  obtain ⟨i,n,h⟩ := r.output_separates k
  apply h
  rw [map_sub,map_smul,r.test_ratio (r.node_first m) n,smul_eq_mul]
  by_cases e : pairing (r.F.output i) C = 0
  · rw [e,mul_zero,mul_zero,sub_zero]
  rw [(r.node_iff _ _).mp m i n e,sub_self]

theorem Case.line_node (a : Case r s) {c : ℂ} {v : V} (n : v ≠ 0)
    (l : r.nodes c ≤ Column.rowLine v) : finrank ℂ (r.nodes c) ≤ 1 := by
  by_contra! m
  have p := a.group_size c
  let D := (r.nodes c).comap (colOuter v)
  have t : D.map (colOuter v) = r.nodes c := by
    apply le_antisymm
    · rintro _ ⟨x,h,rfl⟩
      exact h
    intro C h
    obtain ⟨x,rfl⟩ := l h
    exact ⟨x,h,rfl⟩
  have inj : Function.Injective ((colOuter v).domRestrict D) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    exact Subtype.ext ((vecMulVec_eq_zero.mp h).resolve_right n)
  rw [← LinearMap.range_domRestrict] at t
  have d : finrank ℂ D = 2 :=
    (LinearMap.finrank_range_of_inj inj).symm.trans (by rw [t];exact le_antisymm p m)
  exact r.thin_nodes a.chosen.smooth a.chosen.ordinary (by decide) a.chosen.two
    (.inl a.broad) c D d v n (fun _ h => h)

namespace Parallel
variable {μ : ℂ} {v : V} (a : Parallel r s μ v)
include a

theorem simple {t : ℂ} (n : t ≠ μ) : r.nodes t ≤ Column.rowLine v := by
  intro C h
  have k : r.nextTest C - μ • C ∈ Column.rowLine v :=
    a.gap_line.le ⟨⟨C,r.node_first h⟩,rfl⟩
  rwa [node_action h,← sub_smul,Submodule.smul_mem_iff _ (sub_ne_zero.mpr n)] at k

theorem other_small {t : ℂ} (n : t ≠ μ) : finrank ℂ (r.nodes t) ≤ 1 :=
  a.line_node a.nv (a.simple n)

theorem separate {C : Mat4} (m : C ∈ r.nodes μ) (l : C ∈ Column.rowLine v) : C = 0 := by
  obtain ⟨x,h⟩ := a.gap_line.ge l
  by_contra n
  obtain ⟨i,k,u⟩ := r.output_separates n
  have t := (r.node_iff μ C).mp m i k u
  apply u
  rw [← h]
  change pairing _ (r.nextTest x.val - μ • x.val) = 0
  rw [map_sub,map_smul,r.test_ratio x.property k,t,smul_eq_mul,sub_self]

end Parallel

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.line_node
#print axioms Rank41.Radial.Quint.Parallel.simple
#print axioms Rank41.Radial.Quint.Parallel.separate

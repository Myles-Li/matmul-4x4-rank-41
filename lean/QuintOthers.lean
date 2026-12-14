import QuintThin

/-! # Three ordinary groups besides the distinguished one -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

namespace Parallel
variable {μ : ℂ} {v : V} (a : Parallel r s μ v)
include a


theorem count (k : ℕ) (D : Submodule ℂ Mat4) (l : D ≤ r.firstPanel)
    (h : ∀ C ∈ D, r.nextTest C ∈ D) (p : D ≤ Column.rowLine v) (q : k ≤ finrank ℂ D) :
    ∃ f : Fin k → ℂ, Function.Injective f ∧ ∀ i, f i ≠ μ ∧
      ∃ C ∈ D, C ∈ r.nodes (f i) ∧ C ≠ 0 := by
  induction k generalizing D with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    have : Nontrivial D := finrank_pos_iff.mp (by omega : 0 < finrank ℂ D)
    let L := (r.nextTest.domRestrict D).codRestrict D fun C => h _ C.property
    obtain ⟨t,w⟩ := Module.End.exists_eigenvalue L
    obtain ⟨C,e⟩ := w.exists_hasEigenvector
    have nc : C.val ≠ 0 := fun j => e.2 (Subtype.ext j)
    have m : C.val ∈ r.nodes t := r.eigen_node l C.property (congrArg Subtype.val e.apply_eq_smul)
    have nt : t ≠ μ := fun j => nc (a.separate (j ▸ m) (p C.property))
    obtain ⟨u,g,b,z⟩ := r.trim_step l h t (a.other_small nt)
    obtain ⟨f,j,v⟩ := ih _ (u.trans l) g (u.trans p) (by omega)
    have ne (i) : t ≠ f i := by
      intro y
      obtain ⟨_,B,hB,mB,nB⟩ := v i
      exact nB (z _ hB (y.symm ▸ mB))
    refine ⟨Fin.cons t f,?_,?_⟩
    · intro i i'
      cases i using Fin.cases <;> cases i' using Fin.cases <;>
        simp [ne,Ne.symm (ne _),j.eq_iff]
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨nt,C.val,C.property,m,nc⟩
    | succ i =>
      obtain ⟨y,B,hB,mB,nB⟩ := v i
      exact ⟨y,B,u hB,mB,nB⟩

theorem ordinary_groups {D : Submodule ℂ Mat4} (l : D ≤ r.firstPanel)
    (h : ∀ C ∈ D, r.nextTest C ∈ D) {k : ℕ} (q : k + 2 ≤ finrank ℂ D) :
    ∃ f : Fin k → ℂ, Function.Injective f ∧ ∀ i, f i ≠ μ ∧
      ∃ u : V, u ≠ 0 ∧ vecMulVec u v ∈ r.nodes (f i) := by
  let Y := LinearMap.range (r.trim D μ)
  have sub : Y ≤ D := by
    rintro _ ⟨C,rfl⟩
    exact D.sub_mem (h _ C.property) (D.smul_mem _ C.property)
  have p : Y ≤ Column.rowLine v := by
    rintro _ ⟨C,rfl⟩
    exact a.gap_line.le ⟨⟨_,l C.property⟩,rfl⟩
  have stable : ∀ C ∈ Y, r.nextTest C ∈ Y := by
    rintro _ ⟨C,rfl⟩
    refine ⟨⟨_,h _ C.property⟩,?_⟩
    change r.nextTest (r.nextTest C.val) - μ • r.nextTest C.val =
      r.nextTest (r.nextTest C.val - μ • C.val)
    rw [map_sub,map_smul]
  have m : (LinearMap.ker (r.trim D μ)).map D.subtype ≤ r.nodes μ := by
    rintro _ ⟨C,z,rfl⟩
    exact r.eigen_node l C.property (sub_eq_zero.mp z)
  have b := (Submodule.finrank_mono m).trans (a.group_size μ)
  rw [Submodule.finrank_map_subtype_eq] at b
  have d := (r.trim D μ).finrank_range_add_finrank_ker
  change finrank ℂ Y + _ = _ at d
  obtain ⟨f,i,w⟩ := a.count k Y (sub.trans l) stable p (by omega)
  refine ⟨f,i,fun j => ?_⟩
  obtain ⟨n,C,c,t,e⟩ := w j
  obtain ⟨u,rfl⟩ := p c
  exact ⟨n,u,fun g => e (by rw [g,map_zero]),t⟩

theorem triple (o : Outside (outputWalls r.F) r.y) :
    ∃ f : Fin 3 → ℂ, Function.Injective f ∧ ∀ i, f i ≠ μ ∧
      ∃ u : V, u ≠ 0 ∧ vecMulVec u v ∈ r.nodes (f i) :=
  a.ordinary_groups inf_le_left (a.stable o) a.second

end Parallel

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Parallel.triple

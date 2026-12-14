import WindowStable

/-! # Separating supported tests by successively removing diagonal values -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


theorem output_separates {C : Mat4} (nc : C ≠ 0) :
    ∃ i ∉ r.I, pairing (r.F.output i) C ≠ 0 := by
  by_contra! bad
  have t (M : Mat4) : pairing C M = 0 := by
    obtain ⟨w,e,z⟩ := r.fills M
    rw [← e,pair_out]
    exact Finset.sum_eq_zero fun i _ => by
      by_cases h : i ∈ r.I
      · rw [z i h,zero_mul]
      rw [bad i h,mul_zero]
  exact nc (by ext i j; simpa using t (Matrix.single i j 1))

theorem eigen_node {D : Submodule ℂ Mat4} (l : D ≤ r.firstPanel)
    {C : Mat4} (m : C ∈ D) {μ : ℂ} (z : r.nextTest C = μ • C) : C ∈ r.nodes μ := by
  apply (r.node_iff μ C).mpr
  intro i hi a
  have h := r.test_ratio (l m) hi
  rw [z,map_smul,smul_eq_mul] at h
  exact mul_right_cancel₀ a h.symm

def trim (D : Submodule ℂ Mat4) (μ : ℂ) :=
  (r.nextTest - μ • LinearMap.id).domRestrict D

theorem trim_step {D : Submodule ℂ Mat4} (l : D ≤ r.firstPanel)
    (h : ∀ C ∈ D, r.nextTest C ∈ D) (μ : ℂ) (k : finrank ℂ (r.nodes μ) ≤ 1) :
    LinearMap.range (r.trim D μ) ≤ D ∧
    (∀ C ∈ LinearMap.range (r.trim D μ), r.nextTest C ∈ LinearMap.range (r.trim D μ)) ∧
    finrank ℂ D ≤ finrank ℂ (LinearMap.range (r.trim D μ)) + 1 ∧
    ∀ C ∈ LinearMap.range (r.trim D μ), C ∈ r.nodes μ → C = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨C,rfl⟩
    exact D.sub_mem (h _ C.property) (D.smul_mem _ C.property)
  · rintro _ ⟨C,rfl⟩
    refine ⟨⟨_,h _ C.property⟩,?_⟩
    change r.nextTest (r.nextTest C.val) - μ • r.nextTest C.val =
      r.nextTest (r.nextTest C.val - μ • C.val)
    rw [map_sub,map_smul]
  · have s : (LinearMap.ker (r.trim D μ)).map D.subtype ≤ r.nodes μ := by
      rintro _ ⟨C,hC,rfl⟩
      exact r.eigen_node l C.property (sub_eq_zero.mp hC)
    have b := (Submodule.finrank_mono s).trans k
    rw [Submodule.finrank_map_subtype_eq] at b
    exact (r.trim D μ).finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add_left b _)
  rintro _ ⟨C,rfl⟩ a
  by_contra b
  obtain ⟨i,hi,t⟩ := r.output_separates b
  have u := (r.node_iff _ _).mp a i hi t
  apply t
  change pairing _ (r.nextTest C.val - μ • C.val) = 0
  rw [map_sub,map_smul,smul_eq_mul,r.test_ratio (l C.property) hi,u,sub_self]

theorem count_nodes (b : ∀ μ, finrank ℂ (r.nodes μ) ≤ 1) (k : ℕ)
    (D : Submodule ℂ Mat4) (l : D ≤ r.firstPanel) (h : ∀ C ∈ D, r.nextTest C ∈ D)
    (a : k ≤ finrank ℂ D) :
    ∃ f : Fin k → ℂ, Function.Injective f ∧ ∀ i, ∃ C ∈ D, C ∈ r.nodes (f i) ∧ C ≠ 0 := by
  induction k generalizing D with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    have : Nontrivial D := finrank_pos_iff.mp (by omega : 0 < finrank ℂ D)
    let L := (r.nextTest.domRestrict D).codRestrict D fun C => h _ C.property
    obtain ⟨μ,w⟩ := Module.End.exists_eigenvalue L
    obtain ⟨C,e⟩ := w.exists_hasEigenvector
    have nc : C.val ≠ 0 := fun t => e.2 (Subtype.ext t)
    have m : C.val ∈ r.nodes μ := r.eigen_node l C.property (congrArg Subtype.val e.apply_eq_smul)
    obtain ⟨s,t,q,u⟩ := r.trim_step l h μ (b μ)
    obtain ⟨f,j,p⟩ := ih _ (s.trans l) t (by omega)
    have ne (i) : μ ≠ f i := by
      intro v
      obtain ⟨B,hB,mB,nB⟩ := p i
      exact nB (u _ hB (v.symm ▸ mB))
    refine ⟨Fin.cons μ f,?_,?_⟩
    · intro i j'
      cases i using Fin.cases <;> cases j' using Fin.cases <;>
        simp [ne,Ne.symm (ne _),j.eq_iff]
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨C.val,C.property,m,nc⟩
    | succ i =>
      obtain ⟨B,hB,mB,nB⟩ := p i
      exact ⟨B,s hB,mB,nB⟩

end Rank41.Radial

#print axioms Rank41.Radial.count_nodes

import StableNodes

/-! # An invariant space of tests is determined by its partition of the labels -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


def fromMasks (F : Square ℂ (Fin n)) (S : Set (Finset (Fin n))) :=
  Submodule.span ℂ {C | ∃ s ∈ S, C ∈ testsOn F s}

abbrev spectrum := Set.range r.groupAt

theorem node_first {μ : ℂ} {C : Mat4} (h : C ∈ r.nodes μ) : C ∈ r.firstPanel := by
  apply (orthMat_iff _ _).mpr
  intro M hm
  obtain ⟨w,m,rfl⟩ := (r.J_mem _).mp hm
  obtain ⟨a,b⟩ := (r.memS _).mp m
  have k : pairing C (r.decode r.P w) = μ * pairing C (out r.F w) := by
    rw [decode,LinearMap.comp_apply,pair_out,pair_out,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change r.ratio i * w i * _ = _
    by_cases s : i ∈ r.I
    · simp [b i s]
    by_cases t : pairing (r.F.output i) C = 0
    · simp [t]
    rw [(r.node_iff _ _).mp h i s t,mul_assoc]
  rw [k,a,map_zero,mul_zero]

theorem invariant_panel (s : ∀ C ∈ r.firstPanel, r.nextTest C ∈ r.firstPanel) :
    r.firstPanel = fromMasks r.F r.spectrum := by
  let D := fromMasks r.F r.spectrum
  have inc (c : ℂ) : r.nodes c ≤ D := fun _ h => Submodule.subset_span ⟨_,⟨c,rfl⟩,h⟩
  apply le_antisymm
  · by_contra bad
    obtain ⟨C,hC,nC⟩ := Set.not_subset.mp (show ¬ (r.firstPanel : Set Mat4) ⊆ D from bad)
    let support (C : Mat4) := {i | i ∉ r.I ∧ pairing (r.F.output i) C ≠ 0}
    let fam := {u | ∃ B ∈ r.firstPanel, B ∉ D ∧ support B = u}
    have ne : fam.Nonempty := ⟨_,_,hC,nC,rfl⟩
    obtain ⟨_,⟨B,m,nb,rfl⟩,mini⟩ := Set.Finite.exists_minimalFor id fam (Set.toFinite _) ne
    have l (i) (hi : i ∉ r.I) (e : pairing (r.F.output i) B ≠ 0) :
        r.nextTest B - r.ratio i • B ∈ D := by
      let A := r.nextTest B - r.ratio i • B
      by_contra no
      have p : A ∈ r.firstPanel := r.firstPanel.sub_mem (s _ m) (r.firstPanel.smul_mem _ m)
      have sub : support A ⊆ support B := by
        rintro j ⟨t,u⟩
        refine ⟨t,fun z => u ?_⟩
        rw [show A = _ - _ from rfl,map_sub,r.test_ratio m t,map_smul,z,mul_zero,smul_zero,sub_self]
      have b : support B ⊆ support A := mini ⟨A,p,no,rfl⟩ sub
      exact (b (show i ∈ support B from ⟨hi,e⟩)).2 (by
        rw [show A = _ - _ from rfl,map_sub,r.test_ratio m hi,map_smul,smul_eq_mul,sub_self])
    obtain ⟨i,hi,ei⟩ := r.output_separates (show B ≠ 0 from fun u => nb (u ▸ D.zero_mem))
    apply nb
    apply inc (r.ratio i)
    apply (r.node_iff _ _).mpr
    intro j hj ej
    by_contra diff
    have a := D.sub_mem (l i hi ei) (l j hj ej)
    rw [sub_sub_sub_cancel_left,← sub_smul] at a
    exact nb ((D.smul_mem_iff (sub_ne_zero.mpr diff)).mp a)
  apply Submodule.span_le.mpr
  rintro B ⟨_,⟨c,rfl⟩,h⟩
  exact r.node_first (μ := c) h

end Rank41.Radial

#print axioms Rank41.Radial.invariant_panel

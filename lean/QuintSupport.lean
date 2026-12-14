import QuintStable

/-! # Five independent tests split by diagonal groups -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


def fixedPart (r : Radial 40) := fromMasks r.F r.spectrum

theorem stable_le {D : Submodule ℂ Mat4} (i : D ≤ r.firstPanel)
    (l : ∀ C ∈ D, r.nextTest C ∈ D) : D ≤ fixedPart r := by
  classical
  by_contra k
  let A := fixedPart r
  obtain ⟨C,hC,nC⟩ := Set.not_subset.mp (show ¬(D : Set Mat4) ⊆ A from k)
  let support (C : Mat4) := {j | j ∉ r.I ∧ weight r C j ≠ 0}
  let fam := {u | ∃ B ∈ D, B ∉ A ∧ support B = u}
  obtain ⟨_,⟨B,m,nb,rfl⟩,mini⟩ := Set.Finite.exists_minimalFor id fam (Set.toFinite _)
    (show fam.Nonempty from ⟨_,C,hC,nC,rfl⟩)
  have drop (j) (hj : j ∉ r.I) (e : weight r B j ≠ 0) :
      r.nextTest B - r.ratio j • B ∈ A := by
    let T := r.nextTest B - r.ratio j • B
    by_contra no
    have p : T ∈ D := D.sub_mem (l _ m) (D.smul_mem _ m)
    have sub : support T ⊆ support B := by
      rintro u ⟨t,g⟩
      refine ⟨t,fun z => g ?_⟩
      change pairing _ (r.nextTest B - r.ratio j • B) = 0
      rw [map_sub,r.test_ratio (i m) t,map_smul,show pairing _ B = 0 from z,mul_zero,smul_zero,sub_zero]
    have b : support B ⊆ support T := mini ⟨T,p,no,rfl⟩ sub
    exact (b (show j ∈ support B from ⟨hj,e⟩)).2 (by
      change pairing _ (r.nextTest B - r.ratio j • B) = 0
      rw [map_sub,r.test_ratio (i m) hj,map_smul,smul_eq_mul,sub_self])
  obtain ⟨j,hj,ej⟩ := r.output_separates (show B ≠ 0 from fun u => nb (u ▸ A.zero_mem))
  apply nb
  have x : B ∈ r.nodes (r.ratio j) := by
    apply (r.node_iff _ _).mpr
    intro t ht et
    by_contra diff
    have b := A.sub_mem (drop j hj ej) (drop t ht et)
    rw [sub_sub_sub_cancel_left,← sub_smul] at b
    exact nb ((A.smul_mem_iff (sub_ne_zero.mpr diff)).mp b)
  exact Submodule.subset_span ⟨_,⟨_,rfl⟩,x⟩

theorem fixed_le (r : Radial 40) : fixedPart r ≤ r.firstPanel := by
  apply Submodule.span_le.mpr
  rintro C ⟨_,⟨c,rfl⟩,m⟩
  exact r.node_first (μ := c) m

theorem Case.five_tests (a : Case r s) (o : Outside (outputWalls r.F) r.y) :
    5 ≤ finrank ℂ (fixedPart r) :=
  a.second.trans (Submodule.finrank_mono (stable_le inf_le_left (a.stable o)))

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.five_tests

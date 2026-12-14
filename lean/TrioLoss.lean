import TrioShorten

/-! # Submodularity and the cost of losing available tests -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


abbrev released (J : Finset Index) := a.saved (a.otherSet \ J)

theorem released_mono {I J : Finset Index} (m : I ⊆ J) : a.released I ≤ a.released J := by
  intro M e
  obtain ⟨d,z⟩ := (isolated_iff _ _ _ _).mp e
  exact (isolated_iff _ _ _ _).mpr ⟨d,fun i n => z _ (Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp n).1,fun t => (Finset.mem_sdiff.mp n).2 (m t)⟩)⟩

def count (J : Finset Index) := finrank ℂ (a.released J)

theorem submodular (I J : Finset Index) :
    a.count I + a.count J ≤ a.count (I ∩ J) + a.count (I ∪ J) := by
  have l : a.released I ⊓ a.released J ≤ a.released (I ∩ J) := by
    rintro M ⟨x,y⟩
    obtain ⟨d,z⟩ := (isolated_iff _ _ _ _).mp x
    obtain ⟨_,w⟩ := (isolated_iff _ _ _ _).mp y
    apply (isolated_iff _ _ _ _).mpr
    refine ⟨d,fun i n => ?_⟩
    obtain ⟨m,q⟩ := Finset.mem_sdiff.mp n
    by_cases t : i ∈ I
    · exact w _ (Finset.mem_sdiff.mpr ⟨m,fun u => q (Finset.mem_inter.mpr ⟨t,u⟩)⟩)
    exact z _ (Finset.mem_sdiff.mpr ⟨m,t⟩)
  have k := sup_le (a.released_mono (Finset.subset_union_left (s₁ := I) (s₂ := J)))
    (a.released_mono (Finset.subset_union_right (s₁ := I) (s₂ := J)))
  unfold count
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,add_comm]
  exact Nat.add_le_add (Submodule.finrank_mono l) (Submodule.finrank_mono k)

theorem upper {J : Finset Index} (m : J ⊆ a.otherSet) :
    ∃ x, OriginalTable (a.count J) x ∧
      x + a.otherSet.card ≤ 32 + finrank ℂ a.remaining + J.card := by
  obtain ⟨x,v,c,t,y⟩ := a.extension (Finset.sdiff_subset (s := a.otherSet) (t := J))
  have e := Nat.add_left_cancel (t.trans (a.total _).symm)
  subst v
  rw [Finset.card_sdiff_of_subset m] at y
  exact ⟨x,c,by omega⟩

theorem lower (p : Augmented r.F r.y) (d : finrank ℂ a.remaining ≤ 5)
    {l : V} (m : ∀ M ∈ a.remaining, M *ᵥ l = 0) {J : Finset Index}
    (q : J ⊆ a.otherSet) (e : Pivots r l J) :
    24 + J.card ≤ a.otherSet.card + a.count J ∧
    (5 ≤ finrank ℂ a.remaining → 26 + J.card ≤ a.otherSet.card + a.count J) := by
  obtain ⟨n,⟨G,g⟩,j⟩ := a.shortened m e
  obtain ⟨u,v⟩ := a.cost p d g
  rw [Fintype.card_fin] at u v
  rw [Finset.card_sdiff_of_subset q] at j
  have b := Finset.card_le_card q
  have c : rk (a.control (a.otherSet \ J)) + a.count J = 8 := a.total _
  omega

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.submodular
#print axioms Rank41.Radial.Quint.Trio.upper
#print axioms Rank41.Radial.Quint.Trio.lower

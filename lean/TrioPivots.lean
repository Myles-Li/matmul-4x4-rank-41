import TrioDouble

/-! # Two adjacent pairs of independently adjustable labels -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}


variable {l : V} {i j b : Index}

theorem Live.pair (p : Live r l i) {x : V} (u : reading r l i x = 0)
    (v : reading r l j x ≠ 0) : Pivots r l {i,j} := by
  let w := (reading r l j x)⁻¹ • x
  have a : reading r l i w = 0 := by unfold w;rw [map_smul,u,smul_zero]
  have d : reading r l j w = 1 := by unfold w;rw [map_smul,smul_eq_mul,inv_mul_cancel₀ v]
  obtain ⟨y,e⟩ := p.unit
  intro k m
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl|rfl
  · refine ⟨y - reading r l j y • w,by rw [map_sub,map_smul,a,smul_zero,e,sub_zero],?_⟩
    intro o n g
    rw [Finset.mem_insert,Finset.mem_singleton] at n
    rw [n.resolve_left g,map_sub,map_smul,d,smul_eq_mul,mul_one,sub_self]
  refine ⟨w,d,?_⟩
  intro o n g
  rw [Finset.mem_insert,Finset.mem_singleton] at n
  rw [n.resolve_right g,a]

namespace Trio
variable (a : Trio r s h k)

theorem adjacent (p : Augmented r.F r.y) (o : Outside (tripleWalls r.F) r.y)
    (n : l ≠ 0) :
    ∃ i ∈ a.otherSet, ∃ j ∈ a.otherSet, ∃ b ∈ a.otherSet,
      i ≠ j ∧ i ≠ b ∧ j ≠ b ∧ Pivots r l {i,j} ∧ Pivots r l {i,b} := by
  have d := (a.only p).2.2
  obtain ⟨i,m,t⟩ := exists_live r n a.otherSet (by omega)
  obtain ⟨x,u,j,e,v⟩ : ∃ x, reading r l i x = 0 ∧
      ∃ j ∈ a.otherSet, reading r l j x ≠ 0 := by
    by_contra! q
    have b : rk (a.outsideReads l) ≤ rk (reading r l i) :=
      rk_mono (fun x y => funext fun j => q x y j j.property)
    have e := ((a.outside_rank p o n).trans b).trans (LinearMap.range _).finrank_le
    rw [finrank_self] at e
    contradiction
  have ne : i ≠ j := fun z => v (z ▸ u)
  have pair := t.pair u v
  have sub : ({i,j} : Finset Index) ⊆ a.otherSet :=
    Finset.insert_subset m (Finset.singleton_subset_iff.mpr e)
  obtain ⟨b,g,h⟩ := exists_live r n (a.otherSet \ {i,j}) (by
    rw [Finset.card_sdiff_of_subset sub,d,Finset.card_pair ne])
  obtain ⟨s,w⟩ := Finset.mem_sdiff.mp g
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at w
  by_cases z : ∃ y, reading r l i y = 0 ∧ reading r l b y ≠ 0
  · obtain ⟨y,u,v⟩ := z
    exact ⟨i,m,j,e,b,s,ne,Ne.symm w.1,Ne.symm w.2,pair,t.pair u v⟩
  push Not at z
  exact ⟨j,e,i,m,b,s,ne.symm,Ne.symm w.2,Ne.symm w.1,by rw [Finset.pair_comm];exact pair,
    by rw [Finset.pair_comm];exact h.pair (z x u) v⟩

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Live.pair
#print axioms Rank41.Radial.Quint.Trio.adjacent

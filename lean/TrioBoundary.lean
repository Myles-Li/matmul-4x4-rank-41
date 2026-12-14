import TrioLive

/-! # One pivot leaves only the case of twenty-two outside labels -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


theorem base_count : rk (a.control a.otherSet) + a.count ∅ = 8 := by
  rw [count,released,Finset.sdiff_empty]
  exact a.total _

theorem pivot_cost (p : Augmented r.F r.y) (d : finrank ℂ a.remaining ≤ 5)
    {l : V} (m : ∀ M ∈ a.remaining, M *ᵥ l = 0) {i} (n : i ∈ a.otherSet) (u : Live r l i) :
    25 ≤ a.otherSet.card + a.count {i} ∧
      (5 ≤ finrank ℂ a.remaining → 27 ≤ a.otherSet.card + a.count {i}) := by
  have h := a.lower p d m (Finset.singleton_subset_iff.mpr n) u.pivot
  rw [Finset.card_singleton] at h
  exact h

theorem only (p : Augmented r.F r.y) :
    finrank ℂ a.remaining = 4 ∧ rk (a.control a.otherSet) = 5 ∧ a.otherSet.card = 22 := by
  have c := a.cases_left p
  unfold boundary Boundary at c
  have d : finrank ℂ a.remaining ≤ 5 := by omega
  obtain ⟨l,n,m⟩ := a.kills p d
  obtain ⟨i,b,u⟩ := exists_live r n a.otherSet (by omega)
  obtain ⟨w,v⟩ := a.pivot_cost p d m b u
  obtain ⟨x,e,g⟩ := a.upper (Finset.singleton_subset_iff.mpr b)
  rw [Finset.card_singleton] at g
  have e₁ := e.2.1
  have e₂ := e.1.2.2.1
  suffices a.otherSet.card ≠ 21 by omega
  intro t
  have z : finrank ℂ a.remaining = 4 ∧ rk (a.control a.otherSet) = 5 := by omega
  obtain ⟨j,q,k⟩ := exists_live r n (a.otherSet.erase i) (by rw [Finset.card_erase_of_mem b,t])
  obtain ⟨nj,a'⟩ := Finset.mem_erase.mp q
  have h := (a.pivot_cost p d m a' k).1
  let I : Finset Index := {i}
  let J : Finset Index := {j}
  have sub : I ∪ J ⊆ a.otherSet := Finset.union_subset (Finset.singleton_subset_iff.mpr b)
    (Finset.singleton_subset_iff.mpr a')
  have size : (I ∪ J).card = 2 := by simp [I,J,nj.symm]
  have dis : I ∩ J = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
    (Finset.disjoint_singleton.mpr nj.symm)
  have r := a.submodular I J
  rw [dis] at r
  obtain ⟨y,o,f⟩ := a.upper sub
  rw [size] at f
  have j := o.1.2.2.1
  have p := a.base_count
  change 25 ≤ a.otherSet.card + a.count I at w
  change 25 ≤ a.otherSet.card + a.count J at h
  omega

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.only

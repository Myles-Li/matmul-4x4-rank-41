import TrioStrip

/-! # Adding the costs of the three selected groups -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}


variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

theorem projection_union (I J : Finset (Fin 40)) (B : X →ₗ[ℂ] Words 40) :
    projection (I ∪ J) B ≤ projection I B + projection J B := by
  apply le_trans _ (rk_prod _ _)
  apply rk_mono
  intro x e
  funext i
  rcases Finset.mem_union.mp i.property with m|m
  · exact congrFun (congrArg Prod.fst e) ⟨i.val,m⟩
  exact congrFun (congrArg Prod.snd e) ⟨i.val,m⟩

omit [FiniteDimensional ℂ X] in
@[simp] theorem projection_empty (B : X →ₗ[ℂ] Words 40) :
    projection ∅ B = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (LinearMap.range ((coordinateMap ∅).comp B)).finrank_le.trans (by simp)

namespace Trio
variable (a : Trio r s h k)

theorem separate {i : Fin 5} {S : Finset (Fin 5)} (n : i ∉ S) :
    Disjoint (footprint r (a.basisTest i)) (S.biUnion fun j => footprint r (a.basisTest j)) := by
  apply Finset.disjoint_left.mpr
  intro j e m
  obtain ⟨b,l,t⟩ := Finset.mem_biUnion.mp m
  have p := within (a.single i) e
  have q := within (a.single b) t
  exact n ((a.distinct ((r.cohort_mem.mp q).2.symm.trans (r.cohort_mem.mp p).2)) ▸ l)

theorem combine (B : X →ₗ[ℂ] Words 40) {b : ℕ}
    (p : ∀ i ∈ a.rest, ∃ T : Submodule ℂ X, finrank ℂ X ≤ finrank ℂ T + b ∧
      ∀ M : firstSlot r, ∀ x ∈ T, oneSide r (a.basisTest i) M ⬝ᵥ B x = 0) :
    18 + projection a.activeSet B ≤ a.activeSet.card + finrank ℂ a.remaining + 3*b := by
  let I := fun i => footprint r (a.basisTest i)
  have aux (S : Finset (Fin 5)) (d : S ⊆ a.rest) :
      4*S.card + projection (S.biUnion I) a.tags + projection (S.biUnion I) B ≤
        (S.biUnion I).card + S.card*b := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S n ih =>
      have l := d (Finset.mem_insert_self i S)
      obtain ⟨T,w,t⟩ := p _ l
      have h := cost_orth (oneSide_loc a.front.cov (a.basisTest i)) B T w
        (by rintro _ ⟨M,rfl⟩;exact t M)
      have f : 4 + projection (I i) a.tags + projection (I i) B ≤ (I i).card + b :=
        (Nat.add_le_add (a.group_first l) le_rfl).trans h
      have u := ih (fun _ m => d (Finset.mem_insert_of_mem m))
      have g : Disjoint (I i) (S.biUnion I) := a.separate n
      rw [Finset.card_insert_of_notMem n,Finset.biUnion_insert,
        Finset.card_union_of_disjoint g,Nat.add_mul,one_mul]
      have y := projection_union (I i) (S.biUnion I) a.tags
      have z := projection_union (I i) (S.biUnion I) B
      omega
  have d := aux a.rest (Finset.Subset.refl _)
  rw [a.rest_card] at d
  change 4*3 + projection a.activeSet a.tags + projection a.activeSet B ≤ a.activeSet.card + 3*b at d
  have l := a.tag_count
  omega

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.projection_union
#print axioms Rank41.Radial.Quint.Trio.combine

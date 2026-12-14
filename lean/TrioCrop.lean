import TrioTwenty

/-! # Tests supported by the selected labels and their extensions -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


def D := ann a.outerPlane

def otherSet := a.chosenSetᶜ

def control (I : Finset (Fin 40)) := Rank41.visible (reflect r.F) a.D I

def saved (I : Finset (Fin 40)) := isolated (reflect r.F) a.D I

theorem other_card : a.otherSet.card + a.activeSet.card = 38 := by
  have b := a.chosenSet.card_compl_add_card
  rw [a.chosen_card,Fintype.card_fin] at b
  unfold otherSet
  omega

theorem D_dim : finrank ℂ a.D = 2 := by
  have h := ann_dim a.outerPlane
  rw [a.outer_dim] at h
  exact Nat.add_left_cancel (n := 2) h

theorem total (I : Finset (Fin 40)) : rk (a.control I) + finrank ℂ (a.saved I) = 8 := by
  have p := isolated_dim (reflect r.F) a.D I
  rw [a.D_dim] at p
  exact p

theorem in_D {i} (m : i ∈ a.rest) : a.u i ∈ a.D := by
  have l : a.outerPlane ≤ perp (a.u i) :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (a.zero₀ (a.rest_mem.mp m).1))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (a.zero₁ (a.rest_mem.mp m).2))
  exact ann_iff.mpr fun _ t => l t

theorem saved_three : 3 ≤ finrank ℂ (a.saved a.otherSet) := by
  let f := fun i : ↥a.rest => a.basisTest i.val
  have u : LinearIndependent ℂ f := a.free.comp _ Subtype.val_injective
  have l : Submodule.span ℂ (Set.range f) ≤ a.saved a.otherSet := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (isolated_iff _ _ _ _).mpr
    refine ⟨outer_columns (a.in_D i.property) _,fun j n => ?_⟩
    have k := Finset.mem_compl.mp n
    change weight r (a.basisTest i.val) j = 0
    by_contra b
    have h : j ∉ r.I := fun t => k (Finset.mem_union_right _ t)
    exact k (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨i.val,i.property,belongs.mpr ⟨h,b⟩⟩))
  have p := Submodule.finrank_mono l
  rwa [finrank_span_eq_card u,Fintype.card_coe,a.rest_card] at p

theorem tables :
    ∃ x y, OriginalTable (finrank ℂ (a.saved a.otherSet)) x ∧
      OriginalTable (finrank ℂ a.remaining) y ∧
      x + 8 = a.chosenSet.card + finrank ℂ a.remaining ∧
      y + rk (a.control a.otherSet) = a.otherSet.card := by
  obtain ⟨x,y,u,v,e,g⟩ := original_split (reflect_correct r.F r.correct) (by simp) a.D_dim a.otherSet
  have j : ann a.D = a.outerPlane := ann_ann _
  have q : a.otherSetᶜ = a.chosenSet := compl_compl _
  rw [j,q] at e v
  have d := isolated_dim (reflect r.F).transpose a.outerPlane a.chosenSet
  rw [a.outer_dim] at d
  refine ⟨x,y,u,v,?_,g⟩
  unfold remaining
  omega

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.saved_three
#print axioms Rank41.Radial.Quint.Trio.tables

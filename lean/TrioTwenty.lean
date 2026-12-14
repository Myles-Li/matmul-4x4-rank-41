import TrioSum

/-! # Twenty dimensions after combining the three tests and the surviving inputs -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


theorem six : finrank ℂ a.remaining ≤ 6 := by
  let T := ((rowOuter a.z).domRestrict (LinearMap.ker a.f)).coprod
    ((rowOuter a.w).domRestrict (LinearMap.ker a.g))
  have u : a.remaining ≤ LinearMap.range T := by
    intro M m
    obtain ⟨x,y,j,k,t⟩ := a.input_rows m
    exact ⟨(⟨_,j⟩,⟨_,k⟩),t.symm⟩
  have b := (Submodule.finrank_mono u).trans T.finrank_range_le
  rwa [finrank_prod,ker_size a.nonzero.1,ker_size a.nonzero.2] at b

theorem twenty : 20 ≤ a.activeSet.card + finrank ℂ a.remaining := by
  let B := (rightData r).domRestrict (Block r)
  have p : 18 + projection a.activeSet B ≤ a.activeSet.card + finrank ℂ a.remaining := by
    rw [← Nat.add_zero (a.activeSet.card + _),← Nat.mul_zero 3]
    apply a.combine
    intro i _
    refine ⟨⊤,by rw [finrank_top,add_zero],fun M x _ => ?_⟩
    rw [show B x = rightData r x.val from rfl,Five.basisTest,oneSide_dot a.front.cov
      (r.node_first (a.single i))]
    exact a.silence (Submodule.mem_sup_left (r.node_first (a.single i))) x.property _
  have j := a.six
  obtain ⟨U,u,d⟩ := Finset.exists_subset_card_eq
    (show 11 ≤ a.activeSet.card by omega)
  have l := project_plane (D := ann r.W) (spin_correct r.correct) (by simp) a.plane U d.ge (by omega)
  rw [ann_ann] at l
  let f : columnsIn r.W →ₗ[ℂ] (↥a.activeSet → ℂ) :=
    (coordinateMap a.activeSet).comp ((rightData r).comp (trMat.domRestrict (columnsIn r.W)))
  have b : rk (Rank41.visible (Restriction.spin r.F) r.W U) ≤ rk f := by
    apply rk_mono
    intro x t
    funext i
    change (Restriction.spin r.F).right i.val x.val = 0
    rw [← transpose_transpose x.val,spin_right]
    exact congrFun t ⟨_,u i.property⟩
  have g : rk f ≤ projection a.activeSet B := by
    apply Submodule.finrank_mono
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨x.val.transpose,?_⟩,rfl⟩
    intro v
    rw [vecMul_transpose]
    exact x.property v
  exact (Nat.add_le_add_left (l.trans (b.trans g)) 18).trans p

theorem chosen_card : a.chosenSet.card = a.activeSet.card + 2 := by
  have t : Disjoint a.activeSet r.I := by
    apply Finset.disjoint_left.mpr
    intro j e
    obtain ⟨_,_,m⟩ := a.active_mem e
    exact (r.cohort_mem.mp m).1
  rw [chosenSet,Finset.card_union_of_disjoint t,a.chosen.two]

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.twenty
#print axioms Rank41.Radial.Quint.Trio.chosen_card

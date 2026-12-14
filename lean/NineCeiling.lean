import NineConstants

/-! # A nine-dimensional bound for the physical image -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


namespace Model
variable (m : Model t)

def readout := (m.assemble m.z).comp m.response

def physical := m.weak.map m.readout

theorem readout_at (x : X) (M : firstSlot r) :
    m.readout (simple x M) = blocks r.F M.val (m.p x) := by
  rw [readout,LinearMap.comp_apply,m.assemble_simple,m.link_start]

theorem loss :
    finrank ℂ ((firstSlot r).map m.constant) ≤
    finrank ℂ ((m.weak ⊓ LinearMap.ker m.readout).map m.evaluation) := by
  apply Submodule.finrank_mono
  rintro _ ⟨M,h,rfl⟩
  let N : firstSlot r := ⟨M,h⟩
  refine ⟨simple m.z N,⟨⟨M,(m.constant_eq N).symm⟩,?_⟩,m.constant_eq N⟩
  change m.readout (simple m.z N) = 0
  rw [m.readout_at,m.zero]
  ext i j
  exact congrFun (map_zero (readAt r.F M)) j

theorem ceiling (d : Section r s t) : finrank ℂ m.physical ≤ 9 := by
  let : AddCommGroup (firstSlot r) := Module.addCommMonoidToAddCommGroup ℂ
  have a := Seven.switch_rank m.weak m.readout m.evaluation
  have l : (m.weak ⊓ LinearMap.ker m.evaluation).map m.readout ≤
      ((LinearMap.ker m.evaluation).map m.response).map (m.assemble m.z) := by
    rintro _ ⟨f,h,rfl⟩
    exact ⟨_,⟨f,h.2,rfl⟩,rfl⟩
  have v := (Submodule.finrank_mono l).trans ((Submodule.finrank_map_le _ _).trans
    (m.response_bound d.chart.chosen.eligible))
  exact (show ∀ a b c e u : ℕ, a+b=c+e → u≤b → c≤u+2 → e≤7 → a≤9 by
    intros;omega) _ _ _ _ _ a m.loss m.weak_gap v

theorem contains (d : Section r s t) (k : RegularAt r.F r.y)
    {T : Tensor 40} (h : T ∈ layer t) : Ten.Horizontal.Realizes r m.physical T := by
  obtain ⟨x,rfl⟩ := m.sur.ge h
  intro M p g
  exact ⟨_,m.weak_simple d k x ⟨M,p⟩ g,m.readout_at _ _⟩

end Model

end Rank41.Nine

#print axioms Rank41.Nine.Model.ceiling
#print axioms Rank41.Nine.Model.contains

import TrioBoundary

/-! # Two independent copies of the readings hidden on the outside labels -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


def outsideReads (l : V) : V →ₗ[ℂ] (↥a.otherSet → ℂ) :=
  LinearMap.pi fun i => reading r l i.val

abbrev hidden (l : V) := LinearMap.ker (a.outsideReads l)

def jointReads (l : V) : a.hidden l × a.hidden l →ₗ[ℂ] Words 40 :=
  let T := (record r).comp ((rowOuter l).domRestrict (a.hidden l))
  T.comp (LinearMap.fst ℂ _ _) - (r.scale r.P).comp (T.comp (LinearMap.snd ℂ _ _))

variable {l : V}

theorem joint_eq (x : a.hidden l × a.hidden l) :
    a.jointReads l x = record r (vecMulVec l x.1.val) -
      r.scale r.P (record r (vecMulVec l x.2.val)) := rfl

theorem hidden_off (x : a.hidden l) {i} (n : i ∉ a.activeSet) :
    record r (vecMulVec l x.val) i = 0 := by
  by_cases t : i ∈ r.I
  · exact (Rank41.off_iff _ _).mp (record_off _ _) _ t
  have j : i ∈ a.otherSet := Finset.mem_compl.mpr fun m => (Finset.mem_union.mp m).elim n t
  rw [record_on _ t]
  exact congrFun (LinearMap.mem_ker.mp x.property) ⟨_,j⟩

theorem hidden_band : ∃ f : Fin 3 → ℂ, Function.Injective f ∧ a.activeSet ⊆ band r f := by
  let e : ↥a.rest ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,a.rest_card])
  let f := fun i => a.t (e.symm i).val
  refine ⟨f,a.distinct.comp (Subtype.val_injective.comp e.symm.injective),?_⟩
  intro j m
  obtain ⟨i,p,q⟩ := a.active_mem m
  obtain ⟨u,v⟩ := r.cohort_mem.mp q
  exact in_band.mpr ⟨u,e ⟨i,p⟩,v.trans (by simp [f])⟩

theorem joint_rank (o : Outside (tripleWalls r.F) r.y) (n : l ≠ 0) :
    projection a.activeSet (a.jointReads l) = finrank ℂ (a.hidden l) + finrank ℂ (a.hidden l) := by
  have j : Function.Injective ((coordinateMap a.activeSet).comp (a.jointReads l)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x m
    have w : a.jointReads l x = 0 := by
      funext i
      by_cases e : i ∈ a.activeSet
      · exact congrFun m ⟨_,e⟩
      rw [a.joint_eq,Pi.sub_apply,scale_apply,a.hidden_off _ e,a.hidden_off _ e,mul_zero,sub_zero]
      rfl
    rw [a.joint_eq,sub_eq_zero] at w
    obtain ⟨f,h,b⟩ := a.hidden_band
    have t := no_return o h w (fun _ u => a.hidden_off _ (fun p => u (b p)))
    rw [t,map_zero,map_zero] at w
    have z := record_inj r (w.trans (map_zero _).symm)
    exact Prod.ext (Subtype.ext ((vecMulVec_eq_zero.mp z).resolve_left n))
      (Subtype.ext ((vecMulVec_eq_zero.mp t).resolve_left n))
  rw [projection,rk,LinearMap.finrank_range_of_inj j,finrank_prod]

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.hidden_band
#print axioms Rank41.Radial.Quint.Trio.joint_rank

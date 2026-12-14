import QuintFive

/-! # The five scalar equations on a center -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Five
variable {h k : V} (a : Five r s h k)
include a


theorem equations {z : V × V} :
    z ∈ center r h k ↔ ∀ i, a.u i ⬝ᵥ z.2 = a.t i * (a.u i ⬝ᵥ z.1) := by
  have p (i) : pairing (form h k z) (a.basisTest i) = 0 ↔
      a.u i ⬝ᵥ z.2 = a.t i * (a.u i ⬝ᵥ z.1) := by
    rw [pairing_swap,form_eq,map_sub,pairing_outer,pairing_outer,basisTest,outer_apply,
      outer_apply,a.first_eval,a.last_eval,one_smul,dotProduct_smul,smul_eq_mul,
      dotProduct_comm z.2,dotProduct_comm z.1,sub_eq_zero]
  change form h k z ∈ orthMat (fixedPart r) ↔ _
  rw [orthMat_iff,← a.spans]
  constructor
  · exact fun e i => (p i).mp (e _ (Submodule.subset_span (Set.mem_range_self i)))
  intro e
  have l : Submodule.span ℂ (Set.range a.basisTest) ≤ LinearMap.ker (pairing (form h k z)) :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact (p i).mpr (e i))
  exact fun _ m => l m

theorem dimension : finrank ℂ (center r h k) = 3 := (a.hinge a.maximal).2.2.1

theorem first_injective {w : V} (m : ((0 : V),w) ∈ center r h k) : w = 0 := by
  let K := center r h k
  let G := (LinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)).comp (sample r h k r.y)
  have onto : Function.Surjective G := by
    intro j
    obtain ⟨u,v,e⟩ := a.front.row
    obtain ⟨z,b⟩ := e.onto j
    obtain ⟨x,t⟩ := (a.hinge a.maximal).2.1.le
      (show (sample r h k).flip a.point z ∈ LinearMap.range ((sample r h k).flip a.point) from
        ⟨z,rfl⟩)
    exact ⟨x,(congrArg Prod.fst t).trans b⟩
  have b := G.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_prod,finrank_self,a.dimension] at b
  have p : a.point ≠ 0 := fun u => r.g.toFrame.left_ne (congrArg Prod.fst (congrArg Subtype.val u))
  have l : Submodule.span ℂ {a.point} ≤ LinearMap.ker G :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (congrArg Prod.fst a.killed)
  have d := Submodule.eq_of_le_of_finrank_le l (by rw [finrank_span_singleton p];omega)
  have u : (⟨(0,w),m⟩ : K) ∈ LinearMap.ker G := by
    apply LinearMap.mem_ker.mpr
    change (r.A (vecMulVec 0 r.y),r.N (vecMulVec 0 r.y)) = (0,0)
    rw [zero_vecMulVec,map_zero,map_zero]
  obtain ⟨c,j⟩ := Submodule.mem_span_singleton.mp (d.ge u)
  have b : c • r.x = 0 := congrArg Prod.fst (congrArg Subtype.val j)
  rw [(smul_eq_zero.mp b).resolve_right r.g.toFrame.left_ne,zero_smul] at j
  exact congrArg Prod.snd (congrArg Subtype.val j.symm)

theorem separates {w : V} (p : ∀ i, a.u i ⬝ᵥ w = 0) : w = 0 :=
  a.first_injective (a.equations.mpr (fun i => by simp [p]))

end Five

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Five.equations
#print axioms Rank41.Radial.Quint.Five.separates

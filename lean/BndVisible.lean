import BndPencil
import CubGeneral

/-! # Detection on two distinct test columns -/

noncomputable section
namespace Rank41.Radial.Bnd
open Module Matrix Rank41.Incidence Restriction Pencil Filter

variable {r s : Radial 40}

theorem sees_of_rank (F : Square ℂ (Fin 40)) {z w : V} (hz : Sees F z)
    (large : ∀ j, rk (Cub.reads F j z) ≤ rk (Cub.reads F j w)) : Sees F w := by
  classical
  intro u nu
  apply Submodule.finrank_eq_zero.mpr
  apply bot_unique
  intro M h
  let j := Finset.univ.filter (fun i => F.left i M ≠ 0)
  have ku : u ∈ fiber (freeInputs F j) w := by
    intro i hi
    exact (mul_eq_zero.mp (congrFun (show send F M (vecMulVec w u) = 0 from h) i)).resolve_left
      (Finset.mem_filter.mp hi).2
  have nz : fiber (freeInputs F j) z ≠ ⊥ := by
    intro e
    have a := Cub.reads_dim F j z
    have b := Cub.reads_dim F j w
    have t := large j
    rw [e,finrank_bot] at a
    rw [Submodule.finrank_eq_zero.mp (show finrank ℂ (fiber (freeInputs F j) w) = 0 by omega),
      Submodule.mem_bot] at ku
    exact nu ku
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have l : M ∈ unseen F (vecMulVec z v) := by
    change send F M (vecMulVec z v) = 0
    funext i
    by_cases t : F.left i M = 0
    · rw [send_apply,t,zero_mul]; rfl
    rw [send_apply,show F.right i (vecMulVec z v) = 0 from
      hv i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩),mul_zero]
    rfl
  rw [Submodule.finrank_eq_zero.mp (hz _ nv)] at l
  exact l

theorem two_visible (m : r.Twin s) :
    ∃ a b : ℂ, a ≠ b ∧ Sees s.F (r.axis a) ∧ Sees s.F (r.axis b) := by
  obtain ⟨a,ha⟩ := m.sees
  have big : ∀ᶠ b : ℂ in cofinite, ∀ j, rk (Cub.reads s.F j (r.axis a)) ≤
      rk (Cub.reads s.F j (r.axis b)) := by
    apply eventually_all.mpr
    intro j
    filter_upwards [Cub.eventual_rank (Cub.reads s.F j (entries r.A *ᵥ r.y))
      (Cub.reads s.F j (entries r.N *ᵥ r.y)) 1 a] with b h
    rw [one_smul] at h
    simp only [axis,map_add,map_smul]
    exact h
  obtain ⟨b,h,v⟩ := (big.and (eventually_cofinite_ne a)).exists
  exact ⟨a,b,v.symm,ha,sees_of_rank s.F ha h⟩

end Rank41.Radial.Bnd

#print axioms Rank41.Radial.Bnd.two_visible

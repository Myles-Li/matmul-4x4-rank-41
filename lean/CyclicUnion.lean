import CyclicDescent

/-! # Different systems at a single weight give the same physical line -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}


variable {r : Radial 40} {m : Model X y} {v : V}

namespace Rows
variable (w u : Rows r m)

theorem pair_rank (a : w.image ≤ single (m := m) v)
    (b : u.image ≤ single (m := m) v) : finrank ℂ (w.image ⊔ u.image : Submodule ℂ (Target X)) ≤ 1 := by
  by_cases e : w.fiber v = ⊥
  · rw [show w.image = ⊥ from (inf_eq_left.mpr a).symm.trans e,bot_sup_eq]
    exact u.single_rank v b
  obtain ⟨x,h,n⟩ := w.weight_present e
  have nv : v ≠ 0 := by
    have f := m.dual.eigen_at h y
    intro z
    rw [m.dual.unit,z,dotProduct_zero,zero_smul] at f
    exact n f
  have room : 8 ≤ finrank ℂ (w.missing x ⊓ u.missing x : Submodule ℂ Mat4) := by
    have cw := w.count h n
    have cu := u.count h n
    have t := Submodule.finrank_sup_add_finrank_inf_eq (w.missing x) (u.missing x)
    have s : w.missing x ⊔ u.missing x ≤ (m.dual.solutions (firstSlot r)).map
        (Motion.testAt (firstSlot r) x) := sup_le (Submodule.map_mono inf_le_left)
          (Submodule.map_mono inf_le_left)
    have k := Submodule.finrank_mono s
    have d := m.dual.solution_rank w.full h n
    rw [first_dim] at d
    have := w.single_rank v a
    have := u.single_rank v b
    omega
  let U := w.image ⊔ u.image
  have j : U ≤ single (m := m) v := sup_le a b
  have q : U ⊓ LinearMap.ker (LinearMap.applyₗ m.z) = ⊥ :=
    bot_unique fun _ c => single_zero (j c.1) c.2
  have f := balance U (LinearMap.applyₗ m.z)
  rw [q,finrank_bot,add_zero] at f
  by_contra! k
  have l : 2 ≤ finrank ℂ (U.map (LinearMap.applyₗ m.z)) := f.symm ▸ k
  have z : ∀ M ∈ w.missing x ⊓ u.missing x, ∀ g ∈ U.map (LinearMap.applyₗ m.z),
      send r.F M (vecMulVec v g) = 0 := by
    rintro M p _ ⟨g,c,rfl⟩
    obtain ⟨g₁,c₁,g₂,c₂,rfl⟩ := Submodule.mem_sup.mp c
    change send r.F M (vecMulVec v (g₁ m.z + g₂ m.z)) = 0
    rw [vecMulVec_add,map_add,w.missing_kills h n M p.1 (g₁ m.z) ⟨_,⟨c₁,a c₁⟩,rfl⟩,
      u.missing_kills h n M p.2 (g₂ m.z) ⟨_,⟨c₂,b c₂⟩,rfl⟩,zero_add]
  exact (Nat.not_lt_of_ge (Nat.add_le_add room l)) (physical_rows r.correct (by decide) nv l z)

end Rows

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Rows.pair_rank

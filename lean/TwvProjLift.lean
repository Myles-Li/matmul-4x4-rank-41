import TwvCancel

/-! # A section of the output projection in the first slot -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


namespace Saving
variable {x y : V} (g : Saving r x y)

def motion (r : Radial 40) (D : Submodule ℂ V) := columnsIn D ⊓ firstSlot r

theorem motion_six (r : Radial 40) (h : finrank ℂ D = 2) :
    6 ≤ finrank ℂ (motion r D) := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq (columnsIn D) (firstSlot r)
  have v := (Submodule.finrank_le (columnsIn D ⊔ firstSlot r)).trans dimM.le
  rw [columns_dim,h,first_dim] at a
  exact (show ∀ d e : ℕ, d+e=4*2+14 → d≤16 → 6≤e by intros; omega) _ _ a v

include g in
theorem left_lift (L : ShortMat) (J : Narrow) (id : L * J = 1)
    (off : ∀ v ∈ ray x ⊔ ray y, L *ᵥ v = 0) :
    ∃ P : Narrow →ₗ[ℂ] Mat4, ∀ A, P A ∈ firstSlot r ∧ L * P A = A.transpose := by
  let U := (mulLeftLinearMap (Fin 4) ℂ L).domRestrict (firstSlot r)
  have su : Function.Surjective U := by
    intro B
    obtain ⟨d,e,h⟩ := g.full
    obtain ⟨u,v⟩ := h.onto (r.A (J * B),r.N (J * B))
    have i : r.A (vecMulVec x u) = r.A (J * B) := congrArg Prod.fst v
    have j : r.N (vecMulVec x u) = r.N (J * B) := congrArg Prod.snd v
    let M := J * B - vecMulVec x u
    have m : M ∈ firstSlot r := first_iff.mpr (by simp [M,i,j])
    refine ⟨⟨M,m⟩,?_⟩
    change L * (J * B - vecMulVec x u) = B
    rw [Matrix.mul_sub,← Matrix.mul_assoc,id,Matrix.one_mul,mul_vecMulVec,
      off x (Submodule.mem_sup_left (in_ray x)),zero_vecMulVec,sub_zero]
  obtain ⟨a,ha⟩ := U.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr su)
  let tr : Narrow →ₗ[ℂ] ShortMat :=
    ⟨⟨Matrix.transpose,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  exact ⟨(firstSlot r).subtype.comp (a.comp tr),fun A =>
    ⟨(a (tr A)).property,LinearMap.congr_fun ha (tr A)⟩⟩

end Saving

end Rank41.Twv

#print axioms Rank41.Twv.Saving.left_lift

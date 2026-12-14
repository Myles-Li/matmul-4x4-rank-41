import DoubleUpper

/-! # A rank estimate for a linear family of complexes -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


open Filter

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] [AddCommGroup Z] [Module ℂ Z]

theorem paired_rank (F G : Y →ₗ[ℂ] Z) (A B : X →ₗ[ℂ] Y)
    (l : ∀ x, F (A x) = 0) (r : ∀ x, G (B x) = 0)
    (m : ∀ x, F (B x) + G (A x) = 0) (p : Function.Injective B) :
    rk F + finrank ℂ X ≤ finrank ℂ Y := by
  have j := (inv_injective (G := ℂ)).tendsto_cofinite.eventually (Motion.keep_injective B A p)
  obtain ⟨t,h,k,n⟩ := ((Motion.keep_rank F G).and (j.and (eventually_cofinite_ne 0))).exists
  have sub : LinearMap.range (A - t⁻¹ • B) ≤ LinearMap.ker (G - t • F) := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,map_sub,map_sub,map_smul,map_smul,r,l,smul_zero,sub_zero,
      zero_sub,smul_neg,smul_inv_smul₀ n,sub_neg_eq_add,add_comm,m]
  have z := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj k] at z
  exact (Nat.add_le_add h z).trans_eq (G - t • F).finrank_range_add_finrank_ker

end Rank41.Ten

#print axioms Rank41.Ten.paired_rank

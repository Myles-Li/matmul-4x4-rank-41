import ExtraTests

/-! # Rank of the projected synthesis map -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Split
variable (s)

theorem loss_count (B : r.pairSpace) :
    rk (s.Z B) + finrank ℂ (s.lost B) = finrank ℂ s.Result := by
  let U := LinearMap.range (syn r B) ⊔ s.effects
  have m : s.lost B = orthMat U := Submodule.ext fun _ => s.lost_iff
  have e : U.map s.effects.mkQ = LinearMap.range (s.Z B) := by
    apply le_antisymm
    · rintro _ ⟨_,h,rfl⟩
      obtain ⟨_,⟨x,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp h
      rw [map_add,show s.effects.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hw,add_zero]
      exact ⟨x,rfl⟩
    rintro _ ⟨x,rfl⟩
    exact ⟨_,Submodule.mem_sup_left ⟨x,rfl⟩,rfl⟩
  have k := Twv.balance U s.effects.mkQ
  have le : s.effects ≤ U := le_sup_right
  rw [e,Submodule.ker_mkQ,inf_eq_right.mpr le] at k
  have z := orthMat_dim U
  rw [← m,← k,add_right_comm] at z
  have q := s.effects.finrank_quotient_add_finrank
  rw [dimM] at q
  exact Nat.add_right_cancel (z.trans q.symm)

theorem onto_iff (B : r.pairSpace) :
    Function.Surjective (s.Z B) ↔ s.lost B = ⊥ := by
  have h := s.loss_count B
  constructor
  · intro e
    rw [rk,LinearMap.range_eq_top.mpr e,finrank_top] at h
    exact Submodule.finrank_eq_zero.mp (Nat.add_left_cancel (h.trans (Nat.add_zero _).symm))
  intro e
  rw [e,finrank_bot,add_zero] at h
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq h)

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.loss_count
#print axioms Rank41.Extra.Split.onto_iff

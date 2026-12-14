import TenMove

/-! # Irreducibility of the normalized slices -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


def Preserved (t : Twv.Frame r) (U : Submodule ℂ r.pairSpace) :=
  ∀ c, ∀ x ∈ U, t.A c x ∈ U

namespace System
variable (g : System t)
include g

theorem irreducible {U : Submodule ℂ r.pairSpace} (p : Preserved t U) (k : U ≠ ⊥) :
    U = ⊤ := by
  obtain ⟨c,d,ne⟩ := t.two_tests g.no (by rw [g.dim];decide)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥U)
  let A : End ℂ U := (t.A c).restrict (p c)
  let B : End ℂ U := (t.A d).restrict (p d)
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr k
  have w : ¬ Eigenline A B := by
    rintro ⟨x,n,a,b,h,l⟩
    exact ne ⟨x.val,fun m => n (Subtype.ext m),a,b,congrArg Subtype.val h,
      congrArg Subtype.val l⟩
  let J := LinearMap.range (A * B - B * A)
  have z : J.map U.subtype = LinearMap.ker t.res := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      rw [LinearMap.mem_ker,LinearMap.sub_apply,map_sub,map_sub,sub_eq_zero]
      exact t.res_switch x.val c d
    rw [mono_dim _ U.subtype_injective,g.loss]
    exact comm_rank w
  have b : LinearMap.ker t.res ≤ U := by
    rw [← z]
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have l : t.live ≤ U.map t.res := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,a,h,rfl⟩
    exact ⟨_,p a _ (b h),rfl⟩
  have m := balance U t.res
  rw [inf_eq_right.mpr b,g.loss] at m
  have n := Submodule.finrank_mono l
  rw [g.live] at n
  exact Submodule.eq_of_le_of_finrank_le le_top (by
    rw [finrank_top,g.dim,← m]
    exact Nat.add_le_add_right n 2)

end System

end Rank41.Ten

#print axioms Rank41.Ten.System.irreducible

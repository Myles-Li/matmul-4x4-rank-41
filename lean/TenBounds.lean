import TenProlong

/-! # The dimensions stop increasing after the third degree -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {X : Type} [AddCommMonoid X] [Module ℂ X]

theorem prolong_bound [Module.Finite ℂ X] (S : Submodule ℂ (V →ₗ[ℂ] X)) (y : V) :
    finrank ℂ (prolong S) ≤ finrank ℂ S + finrank ℂ (central S y) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  let _ := finite_VHom (X := X)
  let _ := finite_VHom (X := V →ₗ[ℂ] X)
  rw [← balance (prolong S) (LinearMap.applyₗ y)]
  exact Nat.add_le_add_right (Submodule.finrank_mono (by
    rintro _ ⟨f,h,rfl⟩
    exact h.1 y)) _

namespace System
variable (g : System t)
include g

theorem edge_dim : finrank ℂ (central t.pool r.y) ≤ 2 := by
  obtain ⟨c,d,k⟩ := t.comm_two g.no (by rw [g.dim];decide)
  let e : (V →ₗ[ℂ] Tensor 40) →ₗ[ℂ] Datum 40 :=
    (LinearMap.applyₗ t.b).comp (LinearMap.applyₗ t.b)
  have sub : (central t.pool r.y).map e ≤ (LinearMap.ker (t.comm c d)).map t.base := by
    rintro _ ⟨f,h,rfl⟩
    obtain ⟨u,m,j⟩ := g.first_center h
    exact ⟨u,m c d,by change t.base u = f t.b t.b; rw [j,t.normalized,t.normalized]⟩
  have z : central t.pool r.y ⊓ LinearMap.ker e = ⊥ := by
    apply bot_unique
    rintro f ⟨h,q⟩
    obtain ⟨u,m,j⟩ := g.first_center h
    change f t.b t.b = 0 at q
    rw [j,t.normalized,t.normalized] at q
    have l := t.base_inj (q.trans (map_zero _).symm)
    rw [Submodule.mem_bot]
    exact LinearMap.ext fun a => LinearMap.ext fun b => by
      rw [j,l,map_zero,map_zero,map_zero]; rfl
  let _ := tensor_finite (n := 40)
  let _ := finite_VHom (X := Tensor 40)
  have v := (t.comm c d).finrank_range_add_finrank_ker
  rw [g.dim] at v
  unfold rk at k
  rw [← balance (central t.pool r.y) e,z,finrank_bot,add_zero]
  apply (Submodule.finrank_mono sub).trans
  rw [mono_dim _ t.base_inj]
  omega

theorem third_bound : finrank ℂ (third t) ≤ 12 := by
  let _ := tensor_finite (n := 40)
  exact (prolong_bound t.pool r.y).trans (Nat.add_le_add g.size.le g.edge_dim)

end System

end Rank41.Ten

#print axioms Rank41.Ten.System.edge_dim
#print axioms Rank41.Ten.System.third_bound

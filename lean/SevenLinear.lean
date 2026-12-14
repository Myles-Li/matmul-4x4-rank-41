import SevenRealize

/-! # The four-dimensional subspace of linear terms -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

def principal : V →ₗ[ℂ] End ℂ V := m.p.comp (m.T.flip m.z)

theorem principal_at (b : V) : m.principal b = m.p (m.T b m.z) := rfl

theorem principal_mem : m.principal ∈ center C y := by
  refine ⟨⟨fun a => m.sur.le ⟨_,rfl⟩,fun a b => m.flip _ _ _⟩,?_⟩
  change m.p (m.T y m.z) = 0
  rw [m.unit,m.zero]

theorem principal_ne : m.principal ≠ 0 :=
  fun h => m.nz (m.sep m.z (fun a => LinearMap.congr_fun h a))

theorem principal_ker : LinearMap.ker m.principal = ray y :=
  m.net.only_radial (z := ⟨m.principal,m.principal_mem.1⟩) m.principal_mem.2 m.principal_ne

def linearPart : V →ₗ[ℂ] X := m.T.flip m.z

theorem linear_injective : Function.Injective m.linearPart := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  have k : a ∈ LinearMap.ker m.principal :=
    LinearMap.mem_ker.mpr ((congrArg m.p h).trans (map_zero m.p))
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp (m.principal_ker.le k)
  rw [map_smul,show m.linearPart y = m.z from m.unit m.z] at h
  rw [(smul_eq_zero.mp h).resolve_right m.nz,zero_smul]

def reduce : X →ₗ[ℂ] V := (LinearMap.applyₗ y).comp m.p

theorem reduce_at (x : X) : m.reduce x = m.p x y := rfl

theorem reduce_full : LinearMap.range m.reduce = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨f,h,u⟩ := m.net.full.ge (show v ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)
  obtain ⟨x,rfl⟩ := m.sur.ge h
  exact ⟨x,u⟩

theorem self_annihilator : LinearMap.range m.linearPart = LinearMap.ker m.reduce := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨b,rfl⟩
    change m.p (m.T b m.z) y = 0
    rw [m.at_y,m.zero]
    rfl
  have e := m.reduce.finrank_range_add_finrank_ker
  rw [m.reduce_full,finrank_top,dimV,dimX] at e
  rw [LinearMap.finrank_range_of_inj m.linear_injective,dimV]
  omega

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.self_annihilator

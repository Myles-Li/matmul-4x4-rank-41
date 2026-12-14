import TwvNoBand

/-! # A one-dimensional radical in a two-dimensional kernel -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem split_two {X Y : Type} [AddCommGroup X] [Module ℂ X] [Module.Finite ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] {D : Submodule ℂ X} (d : finrank ℂ D = 2)
    {u v : X} (hu : u ∈ D) (nu : u ≠ 0) (hv : v ∈ D)
    (p : X →ₗ[ℂ] Y) (zu : p u = 0) (nv : p v ≠ 0) :
    ∀ x ∈ D, ∃ a b : ℂ, x = a • u + b • v := by
  let f : Two →ₗ[ℂ] X :=
    (LinearMap.fst ℂ ℂ ℂ).smulRight u + (LinearMap.snd ℂ ℂ ℂ).smulRight v
  have i : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    change x.1 • u + x.2 • v = 0 at e
    have h := congrArg p e
    rw [map_add,map_smul,map_smul,zu,smul_zero,zero_add,map_zero] at h
    have z := (smul_eq_zero.mp h).resolve_right nv
    rw [z,zero_smul,add_zero] at e
    exact Prod.ext ((smul_eq_zero.mp e).resolve_right nu) z
  have eq : LinearMap.range f = D := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩
      exact D.add_mem (D.smul_mem x.1 hu) (D.smul_mem x.2 hv)
    rw [LinearMap.finrank_range_of_inj i,d,dim_two]
  intro x hx
  rw [← eq] at hx
  obtain ⟨z,rfl⟩ := hx
  exact ⟨z.1,z.2,rfl⟩

namespace Frame
variable (t : Frame r)

def nullRows : Submodule ℂ r.pairSpace :=
  ⨅ c, LinearMap.ker (t.res.comp (t.A c))

theorem null_iff (u : r.pairSpace) :
    u ∈ t.nullRows ↔ ∀ c, t.res (t.A c u) = 0 := by
  simp only [nullRows,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply]

theorem null_le : t.nullRows ≤ LinearMap.ker t.res := by
  intro u hu
  simpa only [LinearMap.mem_ker,t.normalized] using (t.null_iff u).mp hu t.b

theorem fill_flat (s : ¬ r.HasPair) (d : finrank ℂ (LinearMap.ker t.res) = 2)
    {u : r.pairSpace} (nu : u ≠ 0) (hu : u ∈ t.nullRows) :
    LinearMap.range (t.A.flip u) = LinearMap.ker t.res := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨c,rfl⟩
    exact (t.null_iff _).mp hu c
  rw [d]
  apply (grid_rank s nu).trans
  apply rk_mono
  intro c h
  change t.A c u = 0 at h
  change r.slice c u = 0
  rw [← t.read,h,map_zero]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.split_two
#print axioms Rank41.Twv.Frame.fill_flat

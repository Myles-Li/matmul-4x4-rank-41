import TwvFaithful

/-! # An auxiliary column covering a prescribed two-plane -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


open Pencil

theorem double_perp (y : V) (hy : y ≠ 0) {c : V} (hc : FreeRow y c) :
    finrank ℂ (perp y ⊓ perp c : Submodule ℂ V) = 2 := by
  obtain ⟨z,hyz,hcz⟩ := hc
  have cn : c ≠ 0 := by rintro rfl; exact hcz (zero_dotProduct _)
  have lt : perp c < perp y ⊔ perp c :=
    lt_of_le_of_ne le_sup_right fun e => hcz ((sup_eq_right.mp e.symm) hyz)
  have h := Submodule.finrank_lt_finrank_of_lt lt
  have d := Submodule.finrank_sup_add_finrank_inf_eq (perp y) (perp c)
  have q := (perp y ⊔ perp c : Submodule ℂ V).finrank_le
  rw [dimV] at q
  rw [perp_dim hy,perp_dim cn] at d
  rw [perp_dim cn] at h
  have u : finrank ℂ (perp y ⊔ perp c : Submodule ℂ V) = 4 := le_antisymm q h
  rw [u] at d
  exact Nat.add_left_cancel (d.trans (show 3+3 = 4+2 by decide))

namespace Basis
variable (b : Basis r)

def initial : r.pairSpace →ₗ[ℂ] V := b.p.symm.toLinearMap.comp b.toFrame.seed

theorem p_initial (u : r.pairSpace) : b.p (b.initial u) = b.toFrame.seed u :=
  b.p.apply_symm_apply _

theorem initial_inj : Function.Injective b.initial := by
  intro u v h
  have k := congrArg b.p h
  rw [b.p_initial,b.p_initial] at k
  exact Subtype.ext (congrArg b.toFrame.left k)

def planeMap (a d : ℂ) := (b.col a d).mulVecLin.comp b.initial

theorem plane_inj (a d : ℂ) (ne : a ≠ 0 ∨ d ≠ 0) :
    Function.Injective (b.planeMap a d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  apply b.initial_inj
  rw [map_zero]
  apply b.seed_detect a d ne (b.initial u) h
  rw [b.p_initial]
  rfl

theorem plane_range (a d : ℂ) (ne : a ≠ 0 ∨ d ≠ 0) {c : V} (hc : FreeRow r.y c)
    (k : ∀ u, b.func a d (b.toFrame.A c u) = 0) :
    LinearMap.range (b.planeMap a d) = perp r.y ⊓ perp c := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨u,rfl⟩
    change r.y ⬝ᵥ (b.col a d *ᵥ b.initial u) = 0 ∧ c ⬝ᵥ (b.col a d *ᵥ b.initial u) = 0
    rw [b.col_eq,b.col_eq,b.p_initial,b.toFrame.T_seed,b.toFrame.T_seed,
      b.toFrame.read_y,map_zero,k]
    exact ⟨rfl,rfl⟩
  rw [double_perp r.y r.g.toFrame.right_ne hc,
    LinearMap.finrank_range_of_inj (b.plane_inj _ _ ne),b.dim_pair]

theorem initial_plane {u : r.pairSpace} {c : V} (h : b.toFrame.A c u = 0)
    (q : r.pairSpace →ₗ[ℂ] V) (v : V) :
    b.toFrame.applyT (b.toFrame.seed u) q *ᵥ v ∈ perp r.y ⊓ perp c := by
  have z (a : V) (ha : b.toFrame.A a u = 0) :
      b.toFrame.applyT (b.toFrame.seed u) q *ᵥ v ∈ perp a := by
    change a ⬝ᵥ (_ *ᵥ v) = 0
    rw [dotProduct_mulVec,b.toFrame.applyT_row,b.toFrame.T_seed,ha,map_zero,zero_dotProduct]
  exact ⟨z _ (b.toFrame.read_y _),z _ h⟩

end Basis

end Rank41.Twv

#print axioms Rank41.Twv.Basis.plane_range
#print axioms Rank41.Twv.Basis.initial_plane

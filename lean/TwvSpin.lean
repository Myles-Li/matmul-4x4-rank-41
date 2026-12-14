import TwvRead

/-! # The first-slot word identity in all matrix directions -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}

namespace Frame
variable (t : Frame r)


def physAt (u : r.pairSpace) : (r.pairSpace →ₗ[ℂ] V) →ₗ[ℂ] Mat4 where
  toFun f := t.phys f u
  map_add' f g := by
    apply Matrix.vecMul_injective
    funext c
    dsimp only
    rw [vecMul_add,t.phys_row,t.phys_row,t.phys_row]
    rfl
  map_smul' s f := by
    apply Matrix.vecMul_injective
    funext c
    dsimp only
    rw [vecMul_smul,t.phys_row,t.phys_row]
    rfl

def liftL : r.pairSpace →ₗ[ℂ] V →ₗ[ℂ] Words n where
  toFun u :=
    { toFun := fun a => t.lift a u
      map_add' := by
        intro x y
        rw [t.lift_eq,t.lift_eq,t.lift_eq,map_add,send_add,
          show t.H (x+y) = t.H x + t.H y from LinearMap.ext (t.H_add x y),
          show t.phys (t.H x+t.H y) u = t.phys (t.H x) u + t.phys (t.H y) u from
            map_add (t.physAt u) (t.H x) (t.H y),
          map_add]
        abel
      map_smul' := by
        intro s x
        rw [t.lift_eq,t.lift_eq,map_smul,send_smul,
          show t.H (s • x) = s • t.H x from LinearMap.ext (t.H_smul x s),
          show t.phys (s • t.H x) u = s • t.phys (t.H x) u from
            map_smul (t.physAt u) s (t.H x),map_smul,
          smul_sub]
        rfl }
  map_add' := fun u v => LinearMap.ext fun x => map_add (t.lift x) u v
  map_smul' := fun s u => LinearMap.ext fun x => map_smul (t.lift x) s u

def spin (u : r.pairSpace) : Mat4 →ₗ[ℂ] Words n :=
  ∑ k : Fin 4, (t.liftL (t.A (Pi.single k 1) u)).comp (atCol (Pi.single k 1))

theorem spin_eq (u : r.pairSpace) (M : Mat4) :
    t.spin u M = ∑ k : Fin 4, t.lift (M *ᵥ Pi.single k 1) (t.A (Pi.single k 1) u) := by
  rw [spin,LinearMap.sum_apply]
  rfl

theorem spin_outer (u : r.pairSpace) (x c : V) :
    t.spin u (vecMulVec x c) = t.lift x (t.A c u) := by
  let f := (t.lift x).comp (t.A.flip u)
  have eq := congrArg f (coord_sum c)
  rw [map_sum] at eq
  simp only [spin,LinearMap.sum_apply,LinearMap.comp_apply,atCol_apply,outer_apply,
    dotProduct_single,mul_one,map_smul]
  simp only [map_smul,f,LinearMap.comp_apply,LinearMap.flip_apply] at eq
  exact eq

theorem spin_surface (u : r.pairSpace) (x c : V) :
    t.spin u (r.surface c x) = t.lift x (t.A c u) := by
  rw [r.surface_apply,r.adjust_eq,map_sub,map_sub,map_smul,map_smul,t.spin_outer,
    t.spin_outer,t.spin_outer,t.read_y,map_zero,map_zero,smul_zero,smul_zero,
    sub_zero,sub_zero]

theorem core_word {M : Mat4} (h : OpenSlot r.F r.i r.j M) (u : r.pairSpace) :
    send r.F M u.val = send r.F r.X (t.phys (t.coreRow M) u) + t.spin u M := by
  let g := (send r.F r.X).comp ((t.physAt u).comp t.coreRow) + t.spin u
  refine from_surface (r := r) (pack r.F u.val) g ?_ h
  intro c x
  change send _ _ _ = send _ _ (t.phys (t.coreRow _) u) + t.spin u _
  rw [t.word_identity,t.spin_surface,show t.coreRow (r.surface c x) = t.rows c x
    from LinearMap.ext (t.core_surface c x)]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.core_word

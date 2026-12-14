import TwvTrace

/-! # A simultaneous lift on all corrected rank-one matrices -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

/-- The matrix whose row against c is f(A_c u). -/
def phys (f : r.pairSpace →ₗ[ℂ] V) : r.pairSpace →ₗ[ℂ] Mat4 where
  toFun u := (LinearMap.toMatrix' (f.comp (t.A.flip u))).transpose
  map_add' u v := by
    apply Matrix.vecMul_injective
    funext c
    simp only [vecMul_add,vecMul_transpose,LinearMap.toMatrix'_mulVec,
      LinearMap.comp_apply,LinearMap.flip_apply,map_add,LinearMap.add_apply]
  map_smul' z u := by
    apply Matrix.vecMul_injective
    funext c
    simp only [vecMul_smul,vecMul_transpose,LinearMap.toMatrix'_mulVec,
      LinearMap.comp_apply,LinearMap.flip_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply]

theorem phys_row (f : r.pairSpace →ₗ[ℂ] V) (u : r.pairSpace) (d : V) :
    vecMul d (t.phys f u) = f (t.A d u) := by
  change vecMul d (LinearMap.toMatrix' _).transpose = _
  rw [vecMul_transpose,LinearMap.toMatrix'_mulVec]
  rfl

theorem phys_off (f : r.pairSpace →ₗ[ℂ] V) (u : r.pairSpace) :
    vecMul r.y (t.phys f u) = 0 := by rw [t.phys_row,t.read_y,map_zero]

def lift (x : V) : r.pairSpace →ₗ[ℂ] Words n :=
  atom r t.b x - (send r.F r.X).comp (t.phys (t.H x))

theorem lift_eq (x : V) (u : r.pairSpace) :
    t.lift x u = send r.F (r.surface t.b x) u.val - send r.F r.X (t.phys (t.H x) u) := rfl

def rows (c x : V) : r.pairSpace →ₗ[ℂ] V :=
  (t.H x).comp (t.A c) + (atRow t.b).comp (t.G c x)

theorem rows_eq (c x : V) (u : r.pairSpace) :
    t.rows c x u = t.H x (t.A c u) + vecMul t.b (t.G c x u) := rfl

theorem rows_action (c x : V) (u : r.pairSpace) :
    t.phys (t.rows c x) u = t.G c x u + t.phys (t.H x) (t.A c u) := by
  apply Matrix.vecMul_injective
  funext d
  dsimp only
  have eq := t.H_comm c d x u
  rw [t.comm_apply,map_sub,t.gap_eq] at eq
  rw [t.phys_row,t.rows_eq,vecMul_add,t.phys_row]
  exact sub_eq_sub_iff_add_eq_add.mp eq

theorem word_identity (c x : V) (u : r.pairSpace) :
    send r.F (r.surface c x) u.val =
      send r.F r.X (t.phys (t.rows c x) u) + t.lift x (t.A c u) := by
  rw [t.rows_action,t.lift_eq,t.split c x,map_add]
  abel

theorem output_identity (c x a : V) (u : r.pairSpace) :
    r.decode (r.surface c x) (t.lift a u) =
      vecMulVec a (t.rows c x u) + t.residual x a (t.A c u) := by
  rw [t.lift_eq,map_sub,t.single,r.decode_x _ (r.surface_off t.cov _ _),
    r.surface_mul _ _ _ (t.phys_off _ _),t.phys_row,t.residual_eq,t.rows_eq,vecMulVec_add]
  abel

theorem square (c x : V) (u : r.pairSpace) :
    r.decode (r.surface c x) (send r.F (r.surface c x) u.val) =
      (2 : ℂ) • vecMulVec x (t.rows c x (t.A c u)) +
        t.residual x x (t.A c (t.A c u)) := by
  rw [t.word_identity c x,map_add,r.decode_x _ (r.surface_off t.cov _ _),
    r.surface_mul _ _ _ (t.phys_off _ _),t.phys_row,t.output_identity,two_smul,add_assoc]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.word_identity
#print axioms Rank41.Twv.Frame.output_identity
#print axioms Rank41.Twv.Frame.square

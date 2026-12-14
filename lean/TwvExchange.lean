import TwvFrame

/-! # Double exchange and the commutator of two normalized slices -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

/-- The value at two unadjusted columns on the normalizing slice. -/
def K (x a : V) : r.pairSpace →ₗ[ℂ] Mat4 :=
  (r.decode (r.surface t.b x)).comp (atom r t.b a)

theorem K_eq (x a : V) (u : r.pairSpace) :
    t.K x a u = r.decode (r.surface t.b x) (send r.F (r.surface t.b a) u.val) := rfl

theorem symm (x a : V) (u : r.pairSpace) : t.K x a u = t.K a x u :=
  r.decode_exchange _ _ _

theorem single (c x a : V) (u : r.pairSpace) :
    r.decode (r.surface c x) (send r.F (r.surface t.b a) u.val) =
      t.K x a (t.A c u) + vecMulVec a (vecMul t.b (t.G c x u)) := by
  rw [r.decode_exchange,t.split c x,map_add,r.decode_x _ (r.surface_off t.cov _ _),
    r.surface_mul _ _ _ (t.decode_diff _ _ _).1,t.symm,t.K_eq]

theorem double (c d x a : V) (u : r.pairSpace) :
    r.decode (r.surface c x) (send r.F (r.surface d a) u.val) =
      t.K x a (t.A c (t.A d u)) + vecMulVec a (vecMul t.b (t.G c x (t.A d u))) +
        vecMulVec x (vecMul c (t.G d a u)) := by
  rw [t.split d a,map_add,t.single,r.decode_x _ (r.surface_off t.cov _ _),
    r.surface_mul _ _ _ (t.decode_diff _ _ _).1]

def comm (c d : V) : End ℂ r.pairSpace :=
  (t.A c).comp (t.A d) - (t.A d).comp (t.A c)

theorem comm_apply (c d : V) (u : r.pairSpace) :
    t.comm c d u = t.A c (t.A d u) - t.A d (t.A c u) := rfl

def gap (c d x : V) : r.pairSpace →ₗ[ℂ] V :=
  (atRow d).comp (t.G c x) - (atRow t.b).comp ((t.G c x).comp (t.A d))

theorem gap_eq (c d x : V) (u : r.pairSpace) :
    t.gap c d x u = vecMul d (t.G c x u) - vecMul t.b (t.G c x (t.A d u)) := rfl

theorem comm_eval (c d x a : V) (u : r.pairSpace) :
    t.K x a (t.comm c d u) =
      vecMulVec a (t.gap c d x u) - vecMulVec x (t.gap d c a u) := by
  have h := r.decode_exchange (r.surface c x) (r.surface d a) u.val
  rw [t.double,t.double,t.symm a x] at h
  rw [t.comm_apply,map_sub,t.gap_eq,t.gap_eq,vecMulVec_sub,vecMulVec_sub]
  rw [show t.K x a (t.A c (t.A d u)) =
    (t.K x a (t.A d (t.A c u)) + vecMulVec x (vecMul t.b (t.G d a (t.A c u))) +
        vecMulVec a (vecMul d (t.G c x u))) - vecMulVec x (vecMul c (t.G d a u)) -
          vecMulVec a (vecMul t.b (t.G c x (t.A d u))) from
            eq_sub_of_add_eq (eq_sub_of_add_eq h)]
  abel

theorem gap_skew (c d x : V) (u : r.pairSpace) :
    t.gap c d x u + t.gap d c x u = 0 := by
  let f := fun z => t.gap c d z u + t.gap d c z u
  have perm (a : V) : vecMulVec a (f x) = vecMulVec x (f a) := by
    have e := t.symm x a (t.comm c d u)
    rw [t.comm_eval,t.comm_eval] at e
    rw [sub_eq_sub_iff_add_eq_add] at e
    unfold f
    rw [vecMulVec_add,vecMulVec_add]
    exact e
  by_contra bad
  have s : (⊤ : Submodule ℂ V) ≤ Pencil.ray x :=
    fun a _ => column_ray (perm a) bad
  have q := (Submodule.finrank_mono s).trans (Pencil.dim_ray x)
  rw [finrank_top,dimV] at q
  contradiction

theorem comm_shape (c d x a : V) (u : r.pairSpace) :
    t.K x a (t.comm c d u) =
      vecMulVec a (t.gap c d x u) + vecMulVec x (t.gap c d a u) := by
  rw [t.comm_eval,eq_neg_of_add_eq_zero_right (t.gap_skew c d a u),
    vecMulVec_neg,sub_neg_eq_add]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.comm_shape

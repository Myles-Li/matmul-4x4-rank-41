import TwvRealize

/-! # Linear coefficients of a simultaneous tensor -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

def rowInv := (((t.R r.X).prod (t.R r.P)).exists_leftInverse_of_injective
  (LinearMap.ker_eq_bot.mpr t.row_inj)).choose

theorem rowInv_eq (u : r.pairSpace) : t.rowInv (t.R r.X u,t.R r.P u) = u :=
  LinearMap.congr_fun (((t.R r.X).prod (t.R r.P)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr t.row_inj)).choose_spec u

def T : V →ₗ[ℂ] t.sys →ₗ[ℂ] r.pairSpace where
  toFun c := t.rowInv.comp (((atRow c).comp t.left).prod ((atRow c).comp t.right))
  map_add' c d := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.prod_apply,
      Function.prod,atRow_apply,add_vecMul]
    exact map_add t.rowInv (vecMul c (t.left v),vecMul c (t.right v))
      (vecMul d (t.left v),vecMul d (t.right v))
  map_smul' z c := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.prod_apply,
      Function.prod,atRow_apply,smul_vecMul,RingHom.id_apply]
    exact map_smul t.rowInv z (vecMul c (t.left v),vecMul c (t.right v))

theorem T_eq (c : V) (v : t.sys) :
    t.T c v = t.rowInv (vecMul c (t.left v),vecMul c (t.right v)) := rfl

theorem T_rows (f : t.ZeroCorrection) (c : V) (v : t.sys) :
    t.R r.X (t.T c v) = vecMul c (t.left v) ∧
    t.R r.P (t.T c v) = vecMul c (t.right v) := by
  obtain ⟨u,hu,hv⟩ := t.row_onto _ _ (t.all_rows f c v)
  rw [t.T_eq,← hu,← hv,t.rowInv_eq]
  exact ⟨rfl,rfl⟩

theorem T_y (v : t.sys) : t.T r.y v = t.lead v := by
  rw [t.T_eq,(t.initial v).1,(t.initial v).2,t.rowInv_eq]

theorem T_seed (c : V) (u : r.pairSpace) : t.T c (t.seed u) = t.A c u := by
  change t.rowInv (vecMul c u.val,vecMul c (r.mate u)) = t.A c u
  rw [← t.row c u,← t.other c u,← t.first,← t.second,t.rowInv_eq]

theorem T_inj {v : t.sys} (h : ∀ c, t.T c v = 0) : v = 0 := by
  have m : v ∈ LinearMap.ker t.lead := LinearMap.mem_ker.mpr ((t.T_y v).symm.trans (h _))
  rw [← t.seed_range] at m
  obtain ⟨u,rfl⟩ := m
  have e := h t.b
  rw [t.T_seed,t.normalized] at e
  rw [e,map_zero]

def applyT (v : t.sys) (q : r.pairSpace →ₗ[ℂ] V) : Mat4 :=
  (LinearMap.toMatrix' (q.comp (t.T.flip v))).transpose

theorem applyT_row (v : t.sys) (q : r.pairSpace →ₗ[ℂ] V) (c : V) :
    vecMul c (t.applyT v q) = q (t.T c v) := by
  rw [applyT,vecMul_transpose,LinearMap.toMatrix'_mulVec]
  rfl

theorem left_T (f : t.ZeroCorrection) (v : t.sys) :
    t.left v = t.applyT v (t.R r.X) := by
  apply Matrix.vecMul_injective
  funext c
  exact ((t.T_rows f c v).1.symm.trans (t.applyT_row _ _ _).symm)

theorem right_T (f : t.ZeroCorrection) (v : t.sys) :
    t.right v = t.applyT v (t.R r.P) := by
  apply Matrix.vecMul_injective
  funext c
  exact ((t.T_rows f c v).2.symm.trans (t.applyT_row _ _ _).symm)

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.T_rows
#print axioms Rank41.Twv.Frame.T_inj

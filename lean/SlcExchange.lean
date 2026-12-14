import SlcTensor

/-! # Exchange on the matrices killing two vectors -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {n : ℕ} {r : Radial n}

theorem varying_column {v w : V} (h : ∀ a : V, ∃ u, vecMulVec a v = vecMulVec w u) :
    v = 0 := by
  by_contra n
  have s : (⊤ : Submodule ℂ V) ≤ ray w := by
    intro a _
    obtain ⟨u,h⟩ := h a
    exact column_ray h n
  have j := (Submodule.finrank_mono s).trans (dim_ray w)
  rw [finrank_top,dimV] at j
  contradiction

theorem surf_eval (r : Radial n) (c x : V) {u : V} (m : r.y ⬝ᵥ u = 0) :
    r.surface c x *ᵥ u = (c ⬝ᵥ u) • x := by
  simp [surface_apply,adjust_eq,sub_mulVec,smul_mulVec,outer_apply,m]

theorem rows_kill {p q : V} {M N : Mat4}
    (mp : M *ᵥ p = 0) (mq : M *ᵥ q = 0)
    (h : ∀ v : V, v ⬝ᵥ p = 0 → v ⬝ᵥ q = 0 → vecMul v N = 0) :
    M * N = 0 := by
  ext i j
  exact congrFun (h (M.row i) (congrFun mp i) (congrFun mq i)) j

namespace Section
variable (s : Section r)

def Commutes (H : Mat4 →ₗ[ℂ] Mat4) (q : V) :=
  ∀ M ∈ s.L, M *ᵥ q = 0 → ∀ N ∈ s.L, N *ᵥ q = 0 → M * H N = N * H M

theorem row_y {H : Mat4 →ₗ[ℂ] Mat4} {q : V} (m : r.y ⬝ᵥ q = 0)
    (e : s.Commutes H q) {M : Mat4} (h : M ∈ s.L) (u : M *ᵥ q = 0) :
    vecMul r.y (H M) = 0 := by
  have x : r.X *ᵥ q = 0 := by rw [outer_apply,m,zero_smul]
  have p : r.P *ᵥ q = 0 := by rw [outer_apply,m,zero_smul]
  have z := e _ s.X_mem x _ s.P_mem p
  rw [vecMulVec_mul,vecMulVec_mul] at z
  have a := congrArg (probe r.q) z
  rw [probe_outer,probe_outer,r.pure.qx,zero_smul,eq_comm,smul_eq_zero] at a
  have hx := a.resolve_left r.pure.qp
  have k : M * H r.X = 0 := by
    apply rows_kill ((space_mem _).mp h).2 u
    intro v vp vq
    apply varying_column (w := r.x)
    intro b
    have f : r.surface v b *ᵥ q = 0 := by rw [surf_eval _ _ _ m,vq,zero_smul]
    have g := e _ (s.surface_mem vp b) f _ s.X_mem x
    rw [r.surface_mul _ _ _ hx,vecMulVec_mul] at g
    exact ⟨_,g⟩
  have w := e _ s.X_mem x _ h u
  rw [k,vecMulVec_mul,vecMulVec_eq_zero] at w
  exact w.resolve_left r.g.toFrame.left_ne

theorem row_off {H : Mat4 →ₗ[ℂ] Mat4} (e : s.Commutes H 0)
    {M : Mat4} (h : M ∈ s.L) {b : V} (bp : b ⬝ᵥ s.p = 0) :
    vecMul b (H M) = 0 := by
  have row {N : Mat4} (a : N ∈ s.L) : vecMul r.y (H N) = 0 :=
    s.row_y (dotProduct_zero _) e a (mulVec_zero _)
  have z : M * H (r.surface b r.x) = 0 := by
    apply rows_kill ((space_mem _).mp h).2 (mulVec_zero _)
    intro v vp _
    apply varying_column (w := r.x)
    intro a
    have g := e _ (s.surface_mem vp a) (mulVec_zero _)
      _ (s.surface_mem bp r.x) (mulVec_zero _)
    rw [r.surface_mul _ _ _ (row (s.surface_mem bp _)),
      r.surface_mul _ _ _ (row (s.surface_mem vp _))] at g
    exact ⟨_,g⟩
  have l := e _ (s.surface_mem bp r.x) (mulVec_zero _) _ h (mulVec_zero _)
  rw [r.surface_mul _ _ _ (row h),z,vecMulVec_eq_zero] at l
  exact l.resolve_left r.g.toFrame.left_ne

theorem exchange (q : V) : s.Commutes (s.H q) q := by
  intro M h u N j v
  have e := s.balance h j q
  rwa [u,v,map_zero,map_zero,map_zero,add_zero,add_zero] at e

end Section
end Rank41.Slc

#print axioms Rank41.Slc.Section.row_y
#print axioms Rank41.Slc.Section.row_off

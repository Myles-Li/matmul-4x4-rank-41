import TwvCover

/-! # The kernel of the two lifted rows -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Basis
variable (b : Basis r)

def W : Submodule ℂ Mat4 := firstSlot r ⊓ LinearMap.ker b.toFrame.R

theorem W_mem {M : Mat4} : M ∈ b.W ↔ M ∈ firstSlot r ∧ b.toFrame.R M = 0 := Iff.rfl

theorem seed_scale {M : Mat4} (h : M ∈ firstSlot r) (u : r.pairSpace) :
    r.scale M (b.toFrame.w (b.toFrame.seed u)) = send r.F M u.val := by
  rw [b.toFrame.w_eq,show b.toFrame.lead (b.toFrame.seed u) = 0 from rfl,map_zero,
    add_zero,r.scale_x _ (b.toFrame.cov _ (first_iff.mp h).1 (first_iff.mp h).2)]
  rfl

theorem seed_zero {M : Mat4} (h : M ∈ b.W) (u : r.pairSpace)
    (kill : ∀ q, M * b.toFrame.applyT (b.toFrame.seed u) q = 0) :
    send r.F M u.val = 0 := by
  obtain ⟨m,v⟩ := b.W_mem.mp h
  obtain ⟨a,d⟩ := first_iff.mp m
  have all (N : Mat4) (e : r.A N = 0) (g : r.N N = 0) :
      r.decode N (send r.F M u.val) = 0 := by
    have z : b.toFrame.applyT (b.toFrame.seed u) (b.toFrame.R M) = 0 := by
      apply Matrix.vecMul_injective
      funext c
      dsimp only
      rw [b.toFrame.applyT_row,v,LinearMap.zero_apply,vecMul_zero]
    rw [← b.seed_scale m u,b.toFrame.squares b.zeroCorrection a d e g,kill,z,
      Matrix.mul_zero,zero_add]

  have hw : send r.F M u.val ∈ r.realWords := by
    rw [← full_kernel b.toFrame.small,Submodule.mem_inf,r.memS,LinearMap.mem_ker]
    refine ⟨⟨?_,fun k hk => by rw [send_apply,b.toFrame.cov _ a d k (r.silent _ hk),zero_mul]⟩,
      all r.P r.pure.ap r.pure.np⟩
    rw [recover _ r.correct,show u.val = b.toFrame.left (b.toFrame.seed u) from rfl,
      b.toFrame.left_T b.zeroCorrection,kill]
  apply physical_ray b.toFrame.cov hw 0
  exact fun c x => ⟨0,by rw [all (r.surface c x) (r.adjust_A _) (r.adjust_N _),vecMulVec_zero]⟩

theorem faithful_col :
    ∃ a d, ∀ M ∈ b.W, M * b.col a d = 0 → M = 0 := by
  obtain ⟨u,c,nu,hu,hc,f⟩ := b.faithful_seed
  obtain ⟨a,d,ne,k⟩ := b.killed_func nu hu
  refine ⟨a,d,?_⟩
  intro M h e
  apply f M (b.W_mem.mp h).1
  apply b.seed_zero h
  intro q
  apply Matrix.mulVec_injective
  funext v
  have eq := b.initial_plane hu q v
  rw [← b.plane_range a d ne hc k] at eq
  obtain ⟨z,hz⟩ := eq
  rw [← mulVec_mulVec,← hz,zero_mulVec]
  change M *ᵥ b.col a d *ᵥ b.initial z = 0
  rw [mulVec_mulVec,e,zero_mulVec]

end Basis

end Rank41.Twv

#print axioms Rank41.Twv.Basis.seed_zero
#print axioms Rank41.Twv.Basis.faithful_col

import TwvTensor

/-! # A correction representing the entire first slot -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem product_sum (M B : Mat4) :
    ∑ i : Fin 4, vecMulVec (M *ᵥ (Pi.single i 1)) (vecMul (Pi.single i 1) B) = M * B := by
  ext i j
  simp [Matrix.sum_apply,vecMulVec_apply,Matrix.mul_apply]

namespace Frame
variable (t : Frame r)

def mix (M : Mat4) (v : t.sys) : Words n :=
  ∑ i : Fin 4, t.lift (M *ᵥ Pi.single i 1) (t.T (Pi.single i 1) v)

theorem mix_off (M : Mat4) (v : t.sys) {i : Fin n} (hi : i ∈ r.I) : t.mix M v i = 0 := by
  simp [mix,Finset.sum_apply,t.lift_off _ _ hi]

theorem mix_out (f : t.ZeroCorrection) (M : Mat4) (v : t.sys) :
    out r.F (t.mix M v) = M * t.left v := by
  rw [mix,map_sum]
  simp only [t.lift_out,(t.T_rows f _ _).1]
  exact product_sum M (t.left v)

theorem mix_decode (f : t.ZeroCorrection) (M : Mat4) (v : t.sys)
    {N : Mat4} (h : r.A N = 0) (k : r.N N = 0) :
    r.decode N (t.mix M v) = M * t.applyT v (t.R N) := by
  rw [mix,map_sum]
  simp only [t.augmented f h k,← t.applyT_row]
  exact product_sum _ _

def spare (M : Mat4) (v : t.sys) := r.scale M (t.w v) - t.mix M v -
  send r.F r.X (t.applyT v (t.R M))

theorem spare_mem (f : t.ZeroCorrection) {M : Mat4} (h : r.A M = 0) (k : r.N M = 0)
    (v : t.sys) : t.spare M v ∈ r.realWords := by
  rw [← full_kernel t.small,Submodule.mem_inf,r.memS,LinearMap.mem_ker,spare]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [map_sub,map_sub,t.mix_out f,recover _ r.correct,vecMulVec_mul,t.applyT_row,t.T_y]
    change r.decode M (t.w v) - _ - _ = 0
    rw [t.w_eq,map_add,r.decode_x _ (t.cov _ h k),t.augmented f h k]
    abel
  · intro i hi
    simp [t.w_off _ hi,t.mix_off _ _ hi,r.silent _ hi]
  · rw [map_sub,map_sub,t.mix_decode f _ _ (N := r.P) r.pure.ap r.pure.np,
      r.decode_x _ (r.g.pure_respects r.pure),vecMulVec_mul,t.applyT_row,t.T_y,
      commute_scale,t.w_shift,map_add,r.decode_x _ (t.cov _ h k),
      t.augmented f h k,t.right_T f]
    abel

theorem spare_exchange (f : t.ZeroCorrection) {M N : Mat4}
    (h : r.A M = 0) (k : r.N M = 0) (u : r.A N = 0) (l : r.N N = 0)
    (v : t.sys) : r.decode N (t.spare M v) = r.decode M (t.spare N v) := by
  simp only [spare,map_sub,t.mix_decode f _ _ h k,t.mix_decode f _ _ u l,
    r.decode_x _ (t.cov _ u l),r.decode_x _ (t.cov _ h k)]
  rw [commute_scale]
  abel

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.spare_mem
#print axioms Rank41.Twv.Frame.spare_exchange

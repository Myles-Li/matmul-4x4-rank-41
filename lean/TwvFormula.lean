import TwvMix

/-! # The extended product and its polarized squares -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem physical_ray {w : Words n} (cov : r.Covered) (hw : w ∈ r.realWords)
    (z : V) (hyp : ∀ c a : V, ∃ u, r.decode (r.surface c a) w = vecMulVec z u) : w = 0 := by
  obtain ⟨B,hB,rfl⟩ := r.in_real.mp hw
  have e : B = 0 := by
    apply Matrix.vecMul_injective
    funext c
    dsimp only
    rw [vecMul_zero]
    by_contra h
    have l : (⊤ : Submodule ℂ V) ≤ Pencil.ray z := by
      intro a _
      obtain ⟨u,eq⟩ := hyp c a
      rw [r.decode_x _ (r.surface_off cov _ _),r.surface_mul _ _ _ hB] at eq
      exact column_ray eq h
    have d := (Submodule.finrank_mono l).trans (Pencil.dim_ray z)
    rw [finrank_top,dimV] at d
    contradiction
  rw [e,map_zero]

namespace Frame
variable (t : Frame r)

theorem surface_spare (f : t.ZeroCorrection) (b x : V) (v : t.sys) :
    t.spare (r.surface b x) v = 0 := by
  apply physical_ray t.cov (t.spare_mem f (M := r.surface b x) (r.adjust_A _) (r.adjust_N _) v) x
  intro c a
  rw [t.spare_exchange f (M := r.surface b x) (N := r.surface c a)
    (r.adjust_A _) (r.adjust_N _) (r.adjust_A _) (r.adjust_N _)]
  obtain ⟨B,hB,h⟩ := r.in_real.mp
    (t.spare_mem f (M := r.surface c a) (r.adjust_A _) (r.adjust_N _) v)
  exact ⟨vecMul b B, by rw [← h,r.decode_x _ (r.surface_off t.cov _ _),
    r.surface_mul _ _ _ hB]⟩

theorem formula (f : t.ZeroCorrection) {M : Mat4} (h : r.A M = 0) (k : r.N M = 0)
    (v : t.sys) :
    r.scale M (t.w v) = t.mix M v + send r.F r.X (t.applyT v (t.R M)) := by
  have zero : t.spare M v = 0 := by
    apply physical_ray t.cov (t.spare_mem f h k v) 0
    intro c a
    exact ⟨0,by rw [t.spare_exchange f h k (N := r.surface c a)
      (r.adjust_A _) (r.adjust_N _),t.surface_spare f,map_zero,vecMulVec_zero]⟩
  unfold spare at zero
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp zero)).trans (add_comm _ _)

theorem squares (f : t.ZeroCorrection) {M N : Mat4}
    (h : r.A M = 0) (k : r.N M = 0) (u : r.A N = 0) (l : r.N N = 0)
    (v : t.sys) :
    r.decode N (r.scale M (t.w v)) =
      M * t.applyT v (t.R N) + N * t.applyT v (t.R M) := by
  rw [t.formula f h k,map_add,t.mix_decode f _ _ u l,r.decode_x _ (t.cov _ u l)]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.formula
#print axioms Rank41.Twv.Frame.squares

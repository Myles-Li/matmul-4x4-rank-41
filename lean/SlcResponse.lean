import SlcGauge

/-! # The row map and the polarized square formula -/

noncomputable section
namespace Rank41.Slc.Axes
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {n : ℕ} {r : Radial n} {s : Section r} (z : Axes s)

theorem axis {q b : V} (m : r.y ⬝ᵥ q = 0) (bp : b ⬝ᵥ s.p = 0) (bq : b ⬝ᵥ q = 1)
    {M : Mat4} (h : M ∈ s.L) (u : M *ᵥ q = 0)
    (p : ∀ a, M * z.T a = M * s.H q (r.surface b a)) (a : V) :
    z.answer a M = vecMulVec a (z.R M) := by
  have f (x : V) : z.answer x M = vecMulVec x (vecMul b (s.H q M)) := by
    have g := z.balance h (s.surface_mem bp x) q
    rw [z.K_eq,z.K_eq,surf_eval _ _ _ m,bq,one_smul,u,map_zero,sub_zero,
      Matrix.mul_sub,p,sub_self,zero_add,z.answer_eq 0,map_zero,map_zero,add_zero,
      r.surface_mul _ _ _ (s.row_y m (s.exchange _) h u)] at g
    exact g
  rw [f,R,LinearMap.comp_apply,f,probe_outer]
  simp [unit0]

theorem respond {M : Mat4} (h : M ∈ s.L) (a : V) :
    z.answer a M = vecMulVec a (z.R M) := by
  let N := r.surface s.b (M *ᵥ z.u)
  have n : N ∈ s.L := s.surface_mem s.bp _
  have v : N *ᵥ z.v = 0 := by rw [surf_eval _ _ _ z.yv,z.bv,zero_smul]
  have u : (M - N) *ᵥ z.u = 0 := by rw [sub_mulVec,surf_eval _ _ _ z.yu,z.bu,one_smul,sub_self]
  have l := z.axis z.yv s.cp z.cv n v (z.second_axis n v) a
  have k := z.axis z.yu s.bp z.bu (s.L.sub_mem h n) u (z.first_axis u) a
  rwa [map_sub,map_sub,vecMulVec_sub,l,sub_left_inj] at k

def spare (q : V) := z.K q - (rowOuter q).comp z.R

theorem spare_eq (q : V) (M : Mat4) :
    z.spare q M = z.K q M - vecMulVec q (z.R M) := rfl

theorem commutes (q : V) : s.Commutes (z.spare q) 0 := by
  intro M m _ N l _
  have e := z.balance m l q
  rw [z.respond m,z.respond l] at e
  rw [z.spare_eq,z.spare_eq,Matrix.mul_sub,Matrix.mul_sub,mul_vecMulVec,mul_vecMulVec,
    sub_eq_sub_iff_add_eq_add]
  exact e

theorem residual_form {M : Mat4} (h : M ∈ s.L) (q : V) :
    ∃ a, z.spare q M = vecMulVec s.p a := by
  obtain ⟨c,e⟩ := normalized_dot s.np
  refine ⟨vecMul c (z.spare q M),?_⟩
  apply Matrix.vecMul_injective
  funext v
  have k : (v - (v ⬝ᵥ s.p) • c) ⬝ᵥ s.p = 0 := by
    rw [sub_dotProduct,smul_dotProduct,dotProduct_comm c s.p,e,smul_eq_mul,mul_one,sub_self]
  have d := s.row_off (z.commutes q) h k
  rw [sub_vecMul,smul_vecMul,sub_eq_zero] at d
  dsimp only
  rw [vecMul_vecMulVec,d]

theorem formula {M : Mat4} (h : M ∈ s.L) (q : V) :
    ∃ a, Twv.diag r.F M (s.word q) =
      record r.F r.i r.j (vecMulVec s.p a + vecMulVec q (z.R M)) + z.F (M *ᵥ q) := by
  obtain ⟨a,e⟩ := z.residual_form h q
  rw [z.spare_eq,sub_eq_iff_eq_add] at e
  exact ⟨a,by rw [z.first h,e]⟩

theorem square {M N : Mat4} (m : M ∈ s.L) (l : N ∈ s.L) (q : V) :
    out r.F (Twv.diag r.F M (Twv.diag r.F N (s.word q))) =
      vecMulVec (M *ᵥ q) (z.R N) + vecMulVec (N *ᵥ q) (z.R M) := by
  obtain ⟨a,e⟩ := z.formula l q
  obtain ⟨op,mp⟩ := (space_mem _).mp m
  rw [e,map_add,diag_record op,map_add,recover _ r.correct,Matrix.mul_add,
    mul_vecMulVec,mul_vecMulVec,mp,zero_vecMulVec,zero_add]
  exact congrArg (_ + ·) ((z.answer_eq _ _).symm.trans (z.respond m _))

end Rank41.Slc.Axes

#print axioms Rank41.Slc.Axes.formula
#print axioms Rank41.Slc.Axes.square

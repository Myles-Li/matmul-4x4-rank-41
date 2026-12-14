import TwinTransfers

/-! # Annihilators of the two radial inputs and one mixed direction -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


def param4 : ℂ × ℂ × ℂ × ℂ →ₗ[ℂ] V where
  toFun z := z.1 • r.x + z.2.1 • r.p + z.2.2.1 • r.d + z.2.2.2 • r.e
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' a b := by simp [smul_add,smul_smul]

theorem span4 (u : V) : ∃ a b c d : ℂ, a • r.x + b • r.p + c • r.d + d • r.e = u := by
  have onto : Function.Surjective r.param4 := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [finrank_prod,V,V4])).mp
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨a,b,c,d⟩ eq
    change a • r.x + b • r.p + c • r.d + d • r.e = 0 at eq
    have hc := congrArg r.obs eq
    have hd := congrArg r.obsN eq
    have hb := congrArg r.q eq
    simp only [map_add,map_smul,r.obs_x,r.obs_p,r.obsN_x,r.obsN_p,r.pure.qx,r.pure.qd,
      r.pure.qe,map_zero,show r.obs r.d = 1 from r.g.ad,show r.obs r.e = 0 from r.g.ae,
      show r.obsN r.d = 0 from r.g.nd,show r.obsN r.e = 1 from r.g.ne,
      mul_zero,zero_add,add_zero,smul_eq_mul,mul_one] at hc hd hb
    subst c d
    have f := (mul_eq_zero.mp hb).resolve_right r.pure.qp
    subst b
    simp [r.g.toFrame.left_ne] at eq
    subst a
    rfl
  obtain ⟨⟨a,b,c,d⟩,p⟩ := onto u
  exact ⟨a,b,c,d,p⟩

theorem axis_dot (t : ℂ) (u : V) : u ⬝ᵥ r.axis t = r.obs u + t * r.obsN u := by
  rw [axis,dotProduct_add,dotProduct_smul,smul_eq_mul,← read_outer,← read_outer]
  rfl

theorem axis_ne (t : ℂ) : r.axis t ≠ 0 := by
  intro bad
  have e := r.axis_dot t r.d
  rw [bad,dotProduct_zero,show r.obs r.d = 1 from r.g.ad,show r.obsN r.d = 0 from r.g.nd,
    mul_zero,add_zero] at e
  exact zero_ne_one e

theorem as_axis {D : Mat4} {w : V} {t : ℂ} (a : r.score w = -t) (b : r.scoreN w = 1)
    (hx : vecMul r.x D = 0) (hp : vecMul r.p D = 0) (hm : vecMul (r.move w) D = 0) :
    D = vecMulVec (r.axis t) (vecMul r.d D) := by
  have he : vecMul r.e D = t • vecMul r.d D := by
    change vecMul (-(r.score w • r.d + r.scoreN w • r.e)) D = 0 at hm
    rw [a,b,one_smul,neg_vecMul,neg_eq_zero,add_vecMul,smul_vecMul,neg_smul,
      neg_add_eq_zero] at hm
    exact hm.symm
  apply Matrix.vecMul_injective
  funext u
  obtain ⟨a₀,b₀,c,d,rfl⟩ := r.span4 u
  dsimp only
  rw [vecMul_vecMulVec,axis_dot]
  simp only [add_vecMul,smul_vecMul,hx,hp,he,map_add,map_smul,r.obs_x,r.obs_p,r.obsN_x,
    r.obsN_p,show r.obs r.d = 1 from r.g.ad,show r.obs r.e = 0 from r.g.ae,
    show r.obsN r.d = 0 from r.g.nd,show r.obsN r.e = 1 from r.g.ne,
    smul_zero,zero_add,add_zero,smul_eq_mul,mul_one,mul_zero]
  rw [add_smul,smul_smul,mul_comm d]

theorem transfer_kernel {s : Radial n} (m : r.Mirror s) {C D : Mat4} {w : V}
    (tr : r.Transfers C (r.dir s.p) D) (pv : r.VanishesOn C r.P)
    (wv : r.VanishesOn C (r.dir w)) : 
    vecMul r.x D = 0 ∧ vecMul r.p D = 0 ∧ vecMul (r.move w) D = 0 := by
  obtain ⟨f,hf⟩ := dot_form s.q
  have qf : s.p ⬝ᵥ f ≠ 0 := by rw [← hf]; exact s.pure.qp
  have yf : r.y ⬝ᵥ f = 0 := by rw [← hf,← m.sx]; exact s.pure.qx
  let z := r.v - ((s.p ⬝ᵥ r.v) / (s.p ⬝ᵥ f)) • f
  have yz : r.y ⬝ᵥ z = 1 := by rw [show z = _ - _ from rfl,dotProduct_sub,dotProduct_smul,yf,
    smul_zero,sub_zero,r.yv]
  have qz : s.p ⬝ᵥ z = 0 := by rw [show z = _ - _ from rfl,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,div_mul_cancel₀ _ qf,sub_self]
  have dir : r.dir s.p = vecMulVec r.x s.p := by
    have ma : r.A (vecMulVec r.x s.p) = 0 := m.scores.1
    have mn : r.N (vecMulVec r.x s.p) = 0 := m.scores.2
    simp [Radial.dir,tangent,move,lift,ma,mn]
  have annihilate (T : Mat4) (k : Respects r.F r.X T) (v : r.VanishesOn C T) :
      vecMul (T *ᵥ z) D = 0 := by
    apply dot_tests
    intro u
    have hit := r.transfer_zero tr (r.dir_kept s.p) k v
      (B := vecMulVec z u) (by rw [dir,vecMulVec_mul,vecMul_vecMulVec,qz,zero_smul,
        vecMulVec_zero])
    rw [mul_vecMulVec,pairing_outer,dotProduct_mulVec,dotProduct_comm] at hit
    exact hit
  have vx : r.VanishesOn C r.X := by
    intro z hz
    have e : r.scale r.X z = z := by
      funext i
      by_cases h : r.F.left i r.X = 0
      · rw [scale_apply,(r.memS _ |>.mp hz).2 i ((mem_zeros _ _).mpr h),mul_zero]
      rw [scale_apply,div_self h,one_mul]
    rw [decode,LinearMap.comp_apply,e,((r.memS _).mp hz).1,map_zero]
  have hx := annihilate r.X (fun _ h => h) vx
  have hp := annihilate r.P (r.g.pure_respects r.pure) pv
  have hm := annihilate _ (r.dir_kept w) wv
  rw [X,outer_apply,yz,one_smul] at hx
  rw [P,outer_apply,yz,one_smul] at hp
  rw [Radial.dir,tangent,add_mulVec,outer_apply,outer_apply,yz,one_smul,add_vecMul,smul_vecMul,
    hx,smul_zero,add_zero] at hm
  exact ⟨hx,hp,hm⟩

theorem transfer_axis {s : Radial n} (m : r.Mirror s) {C D : Mat4} {w : V} {t : ℂ}
    (a : r.score w = -t) (b : r.scoreN w = 1)
    (tr : r.Transfers C (r.dir s.p) D) (pv : r.VanishesOn C r.P)
    (wv : r.VanishesOn C (r.dir w)) : ∃ v, D = vecMulVec (r.axis t) v := by
  obtain ⟨hx,hp,hm⟩ := r.transfer_kernel m tr pv wv
  exact ⟨_,r.as_axis a b hx hp hm⟩

end Rank41.Radial

#print axioms Rank41.Radial.as_axis
#print axioms Rank41.Radial.transfer_axis

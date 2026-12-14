import SlcExchange

/-! # Choosing a single lift for two independent directions -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {n : ℕ} {r : Radial n} {s : Section r}

structure Axes (s : Section r) where
  u : V
  v : V
  yu : r.y ⬝ᵥ u = 0
  yv : r.y ⬝ᵥ v = 0
  bu : s.b ⬝ᵥ u = 1
  bv : s.b ⬝ᵥ v = 0
  cu : s.c ⬝ᵥ u = 0
  cv : s.c ⬝ᵥ v = 1

namespace Axes
variable (z : Axes s)

theorem H_add {M : Mat4} (h : M ∈ s.L) (u v : V) :
    s.H (u+v) M = s.H u M + s.H v M := by
  apply record_inj r
  have e := s.first h (u+v)
  rw [map_add s.word,map_add,s.first h,s.first h,mulVec_add,map_add] at e
  rw [map_add]
  exact add_right_cancel (e.symm.trans (add_add_add_comm _ _ _ _))

def G : V →ₗ[ℂ] Mat4 := (s.H z.u).comp (r.surface s.b) - (s.H z.v).comp (r.surface s.c)

theorem G_eq (x : V) : z.G x = s.H z.u (r.surface s.b x) - s.H z.v (r.surface s.c x) := rfl

theorem Gy (x : V) : vecMul r.y (z.G x) = 0 := by
  let B := r.surface s.b x
  let C := r.surface s.c x
  have b : B ∈ s.L := s.surface_mem s.bp x
  have c : C ∈ s.L := s.surface_mem s.cp x
  have m : r.y ⬝ᵥ (z.u + z.v) = 0 := by rw [dotProduct_add,z.yu,z.yv,zero_add]
  have n : (B-C) *ᵥ (z.u+z.v) = 0 := by
    rw [sub_mulVec,surf_eval _ _ _ m,surf_eval _ _ _ m,dotProduct_add,dotProduct_add,
      z.bu,z.bv,z.cu,z.cv,add_zero,zero_add,sub_self]
  have k := s.row_y m (s.exchange _) (s.L.sub_mem b c) n
  have e := s.row_y z.yv (s.exchange _) b (by rw [surf_eval _ _ _ z.yv,z.bv,zero_smul])
  have f := s.row_y z.yu (s.exchange _) c (by rw [surf_eval _ _ _ z.yu,z.cu,zero_smul])
  rw [map_sub,H_add b,H_add c,vecMul_sub,vecMul_add,vecMul_add,e,f,add_zero,zero_add] at k
  rw [z.G_eq,vecMul_sub]
  exact k

def T : V →ₗ[ℂ] Mat4 :=
  (s.H z.u).comp (r.surface s.b) - (rowOuter z.u).comp ((atRow s.b).comp z.G)

theorem T_eq (x : V) : z.T x = s.H z.u (r.surface s.b x) -
    vecMulVec z.u (vecMul s.b (z.G x)) := rfl

theorem first_axis {M : Mat4} (m : M *ᵥ z.u = 0) (x : V) :
    M * z.T x = M * s.H z.u (r.surface s.b x) := by
  rw [z.T_eq,Matrix.mul_sub,mul_vecMulVec,m,zero_vecMulVec,sub_zero]

theorem second_axis {M : Mat4} (h : M ∈ s.L) (m : M *ᵥ z.v = 0) (x : V) :
    M * z.T x = M * s.H z.v (r.surface s.c x) := by
  let D := z.G x - vecMulVec z.u (vecMul s.b (z.G x))
  have y : vecMul r.y D = 0 := by
    rw [show D = _ - _ from rfl,vecMul_sub,z.Gy,vecMul_vecMulVec,z.yu,zero_smul,sub_zero]
  have b : vecMul s.b D = 0 := by
    rw [show D = _ - _ from rfl,vecMul_sub,vecMul_vecMulVec,z.bu,one_smul,sub_self]
  have zero : M * D = 0 := by
    obtain ⟨a,d,e,eq⟩ := s.decompose h
    rw [eq,add_mulVec,add_mulVec,outer_apply,outer_apply,outer_apply,
      z.bv,z.cv,z.yv,zero_smul,one_smul,zero_smul,zero_add,add_zero] at m
    rw [eq,m,zero_vecMulVec,add_zero,Matrix.add_mul,vecMulVec_mul,vecMulVec_mul,
      b,y,vecMulVec_zero,vecMulVec_zero,zero_add]
  have w : z.T x - s.H z.v (r.surface s.c x) = D := by
    unfold D
    rw [z.T_eq,z.G_eq]
    abel
  rw [← sub_eq_zero,← Matrix.mul_sub,w,zero]

def F : V →ₗ[ℂ] Words n := s.lift + (record r.F r.i r.j).comp z.T

def K (q : V) := s.H q - z.T.comp (atCol q)

theorem K_eq (q : V) (M : Mat4) : z.K q M = s.H q M - z.T (M *ᵥ q) := rfl

theorem first {M : Mat4} (h : M ∈ s.L) (q : V) :
    Twv.diag r.F M (s.word q) = record r.F r.i r.j (z.K q M) + z.F (M *ᵥ q) := by
  rw [s.first h,z.K_eq,F,map_sub,LinearMap.add_apply,LinearMap.comp_apply]
  abel

def answer (a : V) := (out r.F).comp (act r.F (z.F a))

theorem answer_eq (a : V) (M : Mat4) : z.answer a M = Twv.raw r.F M (z.F a) := by
  rw [answer,LinearMap.comp_apply,act_eq]
  rfl

theorem balance {M N : Mat4} (m : M ∈ s.L) (l : N ∈ s.L) (q : V) :
    M * z.K q N + z.answer (N *ᵥ q) M = N * z.K q M + z.answer (M *ᵥ q) N := by
  have a := commute r.F M N (s.word q)
  rw [z.first l,z.first m,map_add,map_add,diag_record ((space_mem _).mp m).1,
    diag_record ((space_mem _).mp l).1] at a
  have h := congrArg (out r.F) a
  rw [map_add,map_add,recover _ r.correct,recover _ r.correct] at h
  rw [z.answer_eq,z.answer_eq]
  exact h

def R : Mat4 →ₗ[ℂ] V := (probe (LinearMap.proj 0)).comp (z.answer unit0)

end Axes
end Rank41.Slc

#print axioms Rank41.Slc.Axes.balance
#print axioms Rank41.Slc.Axes.second_axis

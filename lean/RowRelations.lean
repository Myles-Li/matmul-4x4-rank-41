import RadialGap

/-! # The linear relation on paired rows -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


/-- Apply a functional to each column, without conjugation. -/
def probe (f : V →ₗ[ℂ] ℂ) : M4 ℂ →ₗ[ℂ] V where
  toFun M := fun k => f (fun j => M j k)
  map_add' M N := by
    funext k
    exact map_add f (fun j => M j k) (fun j => N j k)
  map_smul' c M := by
    funext k
    exact map_smul f c (fun j => M j k)

@[simp] theorem probe_outer (f : V →ₗ[ℂ] ℂ) (u v : V) :
    probe f (vecMulVec u v) = f u • v := by
  funext k
  change f (fun j => u j * v k) = f u * v k
  have z : (fun j => u j * v k) = v k • u := by
    funext j
    simp [mul_comm]
  rw [z,map_smul,smul_eq_mul,mul_comm]

/-- All the silent reads vanish on the joint kernel. -/
def Covered : Prop :=
  ∀ M, r.A M = 0 → r.N M = 0 → Respects r.F r.X M

/-- The space contains every row pair of a radial input and its mate.
Using this intrinsic condition avoids making any noncanonical lift. -/
def E : Submodule ℂ (V × V) where
  carrier := {z | ∀ u : V, (u = r.x ∨ r.Covered) → ∃ w : Word ℂ (Fin n),
    (∀ k ∈ r.I, w k = 0) ∧ out r.F w = vecMulVec u z.1 ∧ r.decode r.P w = vecMulVec u z.2}
  zero_mem' := by
    intro u _
    exact ⟨0,fun _ _ => rfl,by simp,by simp⟩
  add_mem' := by
    intro a b ha hb u hu
    obtain ⟨v,vi,vo,vd⟩ := ha u hu
    obtain ⟨w,wi,wo,wd⟩ := hb u hu
    exact ⟨v+w,fun k hk => by simp [vi k hk,wi k hk],by simp [vo,wo,vecMulVec_add],
      by simp [vd,wd,vecMulVec_add]⟩
  smul_mem' := by
    intro c z hz u hu
    obtain ⟨w,wi,wo,wd⟩ := hz u hu
    exact ⟨c • w,fun k hk => by simp [wi k hk],by simp [wo,vecMulVec_smul],
      by simp [wd,vecMulVec_smul]⟩

def H := r.E.map (LinearMap.fst ℂ V V)

theorem H_mem (u : V) : u ∈ r.H ↔ ∃ v, (u,v) ∈ r.E := by
  constructor
  · rintro ⟨⟨s,t⟩,h,rfl⟩
    exact ⟨t,h⟩
  · rintro ⟨v,h⟩
    exact ⟨(u,v),h,rfl⟩

/-- Correct a prescribed rank-one matrix in the y direction. -/
theorem correct_matrix (u z : V) (hu : u = r.x ∨ r.Covered) :
    ∃ L, Respects r.F r.X L ∧
       ∀ B : M4 ℂ, vecMul r.y B = 0 → L * B = vecMulVec u (vecMul z B) := by
  let v := lift r.A r.N u r.d r.e z
  let L := tangent u r.y v z
  refine ⟨L,?_,?_⟩
  · rcases hu with rfl | cov
    · have h := lift_eq r.g.toFrame z
      exact r.g.inactive v z h.1 h.2
    · apply cov <;>
        simp [L,tangent,v,lift,A,N,neg_vecMulVec,add_vecMulVec,smul_vecMulVec,
          r.g.ad,r.g.ae,r.g.nd,r.g.ne]
  · intro B hB
    rw [show L = _ + _ from rfl,Matrix.add_mul,vecMulVec_mul,vecMulVec_mul,hB,
      vecMulVec_zero,zero_add]

theorem paired_rows {B C : M4 ℂ} (eq : send r.F r.X C = send r.F r.P B) (z : V) :
    (vecMul z B,vecMul z C) ∈ r.E := by
  obtain ⟨b,c⟩ := r.pair_rows eq
  intro u hu
  obtain ⟨L,a,prod⟩ := r.correct_matrix u z hu
  exact ⟨send r.F L B,fun k hk => by rw [send_apply,a k (r.silent k hk),zero_mul],
    (recover _ r.correct L B).trans (prod B b),
    (r.exchange_pair eq L a).trans (prod C c)⟩

theorem pair_to_H {B : M4 ℂ} (h : B ∈ r.pairSpace) (z : V) :
    vecMul z B ∈ r.H := by
  obtain ⟨C,hC⟩ := (r.pair_mem B).mp h
  exact (r.H_mem _).mpr ⟨_,r.paired_rows hC z⟩

theorem from_E {z t : V} (e : (z,t) ∈ r.E) :
    vecMulVec r.p z - vecMulVec r.x t ∈ r.J := by
  obtain ⟨w,wi,wo,wd⟩ := e r.x (Or.inl rfl)
  let B := vecMulVec r.v z
  refine (r.J_mem _).mpr ⟨send r.F r.X B - w,?_,?_⟩
  · rw [memS,map_sub,recover _ r.correct,vecMulVec_mul,wo]
    exact ⟨by simp [B,vecMul_vecMulVec,r.yv],
      fun k hk => by simp [r.silent k hk,wi k hk]⟩
  · rw [map_sub,decode_x _ _ (r.g.pure_respects r.pure),wd,vecMulVec_mul]
    simp [B,vecMul_vecMulVec,r.yv]

theorem vertical_in_J (cov : r.Covered) {t : V} (h : ((0 : V),t) ∈ r.E) (u : V) : vecMulVec u t ∈ r.J := by
  obtain ⟨w,wi,outw,dw⟩ := h u (Or.inr cov)
  exact (r.J_mem _).mpr ⟨w,(r.memS _).mpr ⟨outw.trans (vecMulVec_zero u),wi⟩,dw⟩

end Rank41.Radial

#print axioms Rank41.Radial.paired_rows
#print axioms Rank41.Radial.from_E

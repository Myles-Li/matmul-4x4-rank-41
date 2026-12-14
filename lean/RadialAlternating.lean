import RadialDimensions
import ThreeCommutators

/-! # Alternating products modulo the radial image -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


def move (b : V) := lift r.A r.N r.x r.d r.e b
def dir (b : V) := tangent r.x r.y (r.move b) b
abbrev score := evalRow r.A r.x

theorem dir_allowed (b : V) : r.A (r.dir b) = 0 ∧ r.N (r.dir b) = 0 :=
  lift_eq r.g.toFrame b

theorem dir_kept (b : V) : Respects r.F r.X (r.dir b) :=
  r.g.inactive (r.move b) b (r.dir_allowed b).1 (r.dir_allowed b).2

theorem move_obs (b : V) : r.obs (r.move b) = -r.score b := by
  apply eq_neg_of_add_eq_zero_left
  have x := (r.dir_allowed b).1
  rw [dir,tangent,map_add] at x
  exact x

theorem obs_x : r.obs r.x = 0 := r.g.ax
theorem obs_p : r.obs r.p = 0 := r.pure.ap

abbrev correction (b : V) := (rowOuter r.v).comp (atRow b)

def raw (b : V) :=
  send r.F (r.dir b) - (send r.F r.X).comp (r.correction b)

theorem raw_mem (b : V) (B : r.U) : r.raw b B ∈ r.S := by
  have hy : vecMul r.y B.val = 0 := B.property
  rw [memS,raw,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,recover _ r.correct,
    recover _ r.correct]
  constructor
  · simp [dir,tangent,correction,Matrix.add_mul,vecMulVec_mul,hy,vecMul_vecMulVec,r.yv]
  · intro k hk
    simp [r.dir_kept b k (r.silent k hk),r.silent k hk]

def rep (b : V) : r.U →ₗ[ℂ] r.S :=
  ((r.raw b).comp r.U.subtype).codRestrict r.S (r.raw_mem b)

def firstMove (b : V) : r.U →ₗ[ℂ] r.Q :=
  r.both.mkQ.comp (r.rep b)

abbrev view : M4 ℂ →ₗ[ℂ] r.D := (LinearMap.range r.observed).mkQ.comp (probe r.obs)

theorem view_zero {w : M4 ℂ} (h : w ∈ r.J) : r.view w = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨w,h⟩,rfl⟩

theorem vanishes (b : V) : r.both ≤ LinearMap.ker
    (r.view.comp ((r.decode (r.dir b)).domRestrict r.S)) := by
  apply sup_le
  · rintro _ ⟨B,rfl⟩
    have hy : vecMul r.y B.val = 0 := B.property
    change r.view (r.decode (r.dir b) (send r.F r.X B)) = 0
    rw [decode_x _ _ (r.dir_kept b)]
    simp only [dir,tangent,Matrix.add_mul,vecMulVec_mul,hy,vecMulVec_zero,zero_add,
      view,LinearMap.comp_apply,probe_outer,r.obs_x,zero_smul,map_zero]
  · rintro _ ⟨B,rfl⟩
    change r.view (r.decode (r.dir b) (send r.F r.P B)) = 0
    have h : r.view (r.decode r.P (r.raw b B.val)) = 0 :=
      r.view_zero ((r.J_mem _).mpr ⟨_,r.raw_mem b B,rfl⟩)
    rw [raw,LinearMap.sub_apply,LinearMap.comp_apply (send r.F r.X),map_sub,
      r.decode_x r.P (r.g.pure_respects r.pure),map_sub,sub_eq_zero] at h
    rw [decode_exchange,h,vecMulVec_mul,view,LinearMap.comp_apply,probe_outer,r.obs_p,
      zero_smul,map_zero]

def secondMove (b : V) : r.Q →ₗ[ℂ] r.D :=
  r.both.liftQ _ (r.vanishes b)

theorem show_correction (b t : V) (B : M4 ℂ) :
    probe r.obs (r.dir b * rowOuter r.v (atRow t B)) = -(r.score b • vecMul t B) := by
  simp only [dir,tangent,rowOuter_apply,atRow_apply,
    Matrix.add_mul,vecMulVec_mul,vecMul_vecMulVec,r.yv,one_smul,map_add,probe_outer,
    r.move_obs,r.obs_x,zero_smul,add_zero,neg_smul]

theorem alternating (b t : V) (B : r.U) :
    r.secondMove b (r.firstMove t B) - r.secondMove t (r.firstMove b B) =
    (LinearMap.range r.observed).mkQ
      (r.score b • vecMul t B.val - r.score t • vecMul b B.val) := by
  change r.view (r.decode (r.dir b) (r.raw t B.val)) -
    r.view (r.decode (r.dir t) (r.raw b B.val)) = _
  simp only [raw,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,
    r.decode_x _ (r.dir_kept _)]
  rw [decode_exchange]
  rw [r.show_correction b t B.val,r.show_correction t b B.val,map_neg,map_neg]
  abel

theorem three_rows :
    ∃ u v, r.score u = 0 ∧ r.score v = 0 ∧ FreeRows r.y u v := by
  have sc : r.score r.c ≠ 0 := r.g.step
  have sy : r.score r.y = 0 := r.g.ax
  obtain ⟨u,v,b,hu,hv⟩ := choose_rows r.score r.g.toFrame.right_ne sy sc
  let u' := u - (r.score u / r.score r.c) • r.c
  let v' := v - (r.score v / r.score r.c) • r.c
  refine ⟨u',v',by rw [show u' = u - (r.score u / r.score r.c) • r.c from rfl,
    map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ sc,sub_self],
    by rw [show v' = v - (r.score v / r.score r.c) • r.c from rfl,
    map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ sc,sub_self],?_⟩
  intro s t
  obtain ⟨B,hB,hC,hU⟩ := b.bd s s
  obtain ⟨M,hM,hK,hV⟩ := b.bk t t
  obtain ⟨A,D,E,eq,m,n,p⟩ := b.split B hB
  obtain ⟨G,H,I,eq',m',n',p'⟩ := b.split M hM
  have d : vecMul u D = s := by
    rw [← eq,vecMul_add,vecMul_add,m.2.2,p.2.1,zero_add,add_zero] at hU
    exact hU
  have g : vecMul v G = t := by
    rw [← eq',vecMul_add,vecMul_add,n'.2.2,p'.2.2,add_zero,add_zero] at hV
    exact hV
  refine ⟨D+G,?_,?_,?_⟩
  · rw [vecMul_add,n.1,m'.1,zero_add]
  · change (D+G).vecMulLinear (u - _ • r.c) = _
    rw [map_sub,map_smul]
    change vecMul u (D+G) - _ • vecMul r.c (D+G) = _
    rw [vecMul_add,vecMul_add,n.2.1,m'.2.1,d,m'.2.2,add_zero,zero_add,smul_zero,sub_zero]
  · change (D+G).vecMulLinear (v - _ • r.c) = _
    rw [map_sub,map_smul]
    change vecMul v (D+G) - _ • vecMul r.c (D+G) = _
    rw [vecMul_add,vecMul_add,n.2.1,m'.2.1,g,n.2.2,zero_add,zero_add,smul_zero,sub_zero]

/-- One first-order variation and two directions on which its score is zero. -/
theorem commutator_bound : 3 * finrank ℂ r.D ≤ 4 * finrank ℂ r.Q := by
  obtain ⟨u,v,hu,hv,free⟩ := r.three_rows
  apply three_commutators (r.secondMove r.c) (r.secondMove u) (r.secondMove v)
    (r.firstMove r.c) (r.firstMove u) (r.firstMove v)
  · intro B
    apply sub_eq_zero.mp
    rw [alternating,hu,hv,zero_smul,zero_smul,sub_zero,map_zero]
  · intro a b
    obtain ⟨s,rfl⟩ := (LinearMap.range r.observed).mkQ_surjective a
    obtain ⟨t,rfl⟩ := (LinearMap.range r.observed).mkQ_surjective b
    obtain ⟨B,hB,hU,hV⟩ := free ((r.score r.c)⁻¹ • s) ((r.score r.c)⁻¹ • t)
    have sc : r.score r.c ≠ 0 := r.g.step
    refine ⟨⟨B,hB⟩,?_,?_⟩
    · rw [alternating,hu,zero_smul,sub_zero,hU,smul_inv_smul₀ sc]
    · rw [alternating,hv,zero_smul,sub_zero,hV,smul_inv_smul₀ sc]

end Rank41.Radial

#print axioms Rank41.Radial.alternating
#print axioms Rank41.Radial.three_rows
#print axioms Rank41.Radial.commutator_bound

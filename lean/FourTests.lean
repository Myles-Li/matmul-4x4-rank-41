import PeakRank
import NodePlane
import TwinAxis

/-! # Independent evaluations on a general pair of columns -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


open Motion

theorem dependent_forms (f g a b : Form) (h : Full f g)
    (p : ∀ x, f x * b x - g x * a x = 0) :
    ∃ c : ℂ, ∀ x, a x = c * f x ∧ b x = c * g x := by
  obtain ⟨d,e,k⟩ := h
  have bd : b d = 0 := by simpa [k.ad,k.nd] using p d
  have ae : a e = 0 := by simpa [k.ae,k.ne] using p e
  have ad : b e = a d := by
    simpa [k.ad,k.ae,k.nd,k.ne,bd,ae,sub_eq_zero] using p (d+e)
  refine ⟨a d,fun x => ?_⟩
  have u := p (x+d)
  have v := p (x+e)
  simp only [map_add,k.ad,k.nd,k.ae,k.ne,bd,ae,ad] at u v
  constructor
  · linear_combination p x - v
  · linear_combination u - p x

theorem broad_null (f : r.BroadColumns) {a : V}
    (h : ∀ b, r.A (vecMulVec a b) = 0 ∧ r.N (vecMulVec a b) = 0) : a = 0 := by
  have p : cols (entries r.A) ⊔ cols (entries r.N) ≤ perp a := by
    apply sup_le
    · rintro _ ⟨w,rfl⟩
      exact (read_outer r.A a w).symm.trans (h w).1
    · rintro _ ⟨w,rfl⟩
      exact (read_outer r.N a w).symm.trans (h w).2
  exact dot_tests (fun w => (dotProduct_comm w a).trans (p (f.ge Submodule.mem_top)))

def pairRestrict (b : V) := ((evalCol r.A b).prod (evalCol r.N b)).domRestrict
  (LinearMap.ker (r.obs.prod r.obsN))

theorem pairRestrict_iff (b : V) : Function.Injective (r.pairRestrict b) ↔
    ∀ a : V, r.A (vecMulVec a r.y) = 0 → r.N (vecMulVec a r.y) = 0 →
      r.A (vecMulVec a b) = 0 → r.N (vecMulVec a b) = 0 → a = 0 := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h a m k j l
    exact congrArg Subtype.val (h ⟨a,Prod.ext m k⟩ (Prod.ext j l))
  intro h a e
  have t : (r.obs a.val,r.obsN a.val) = (0,0) := a.property
  exact Subtype.ext (h _ (congrArg Prod.fst t) (congrArg Prod.snd t)
    (congrArg Prod.fst e) (congrArg Prod.snd e))

theorem four_general (g : r.Strong) (f : r.BroadColumns) :
    General (fun b => ∀ a : V, r.A (vecMulVec a r.y) = 0 → r.N (vecMulVec a r.y) = 0 →
      r.A (vecMulVec a b) = 0 → r.N (vecMulVec a b) = 0 → a = 0) := by
  constructor
  · let u := evalRow r.A r.p
    let v := evalRow r.N r.p
    obtain ⟨b,h⟩ : ∃ b, r.score b * v b - r.scoreN b * u b ≠ 0 := by
      by_contra! h
      obtain ⟨c,m⟩ := dependent_forms _ _ _ _ g.row h
      apply r.pure.independent c
      apply sub_eq_zero.mp
      apply r.broad_null f
      intro b
      rw [sub_vecMulVec,smul_vecMulVec,map_sub,map_sub,map_smul,map_smul]
      exact ⟨sub_eq_zero.mpr (m b).1,sub_eq_zero.mpr (m b).2⟩
    refine ⟨b,fun a p q s t => ?_⟩
    obtain ⟨i,j,k,l,rfl⟩ := r.span4 a
    change r.obs _ = 0 at p
    change r.obsN _ = 0 at q
    simp only [map_add,map_smul,r.obs_x,r.obs_p,r.obsN_x,r.obsN_p,
      show r.obs r.d = 1 from r.g.ad,show r.obs r.e = 0 from r.g.ae,
      show r.obsN r.d = 0 from r.g.nd,show r.obsN r.e = 1 from r.g.ne,
      smul_eq_mul,mul_one,mul_zero,zero_add,add_zero] at p q
    subst k l
    simp only [zero_smul,add_zero,add_vecMulVec,smul_vecMulVec,map_add,map_smul,smul_eq_mul] at s t ⊢
    change i * r.score b + j * u b = 0 at s
    change i * r.scoreN b + j * v b = 0 at t
    have hi : i = 0 := (mul_eq_zero.mp (show i * (r.score b*v b-r.scoreN b*u b) = 0 by
      linear_combination v b * s - u b * t)).resolve_right h
    have hj : j = 0 := (mul_eq_zero.mp (show j * (r.score b*v b-r.scoreN b*u b) = 0 by
      linear_combination r.score b * t - r.scoreN b * s)).resolve_right h
    rw [hi,hj,zero_smul,zero_smul,add_zero]
  intro b l z
  filter_upwards [keep_injective _ (r.pairRestrict z) ((r.pairRestrict_iff b).mpr l)] with t i
  apply (r.pairRestrict_iff _).mp
  have e : r.pairRestrict (z - t • b) = r.pairRestrict z - t • r.pairRestrict b := by
    apply LinearMap.ext
    intro a
    apply Prod.ext <;> simp [pairRestrict,vecMulVec_sub,vecMulVec_smul]
  rwa [e]

end Rank41.Radial

#print axioms Rank41.Radial.four_general

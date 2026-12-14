import PolesFull

/-! # Two row positions on each physical plane -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil

theorem slots_independent : LinearIndependent ℂ slot := by
  rw [Fintype.linearIndependent_iff]
  intro f h i
  have e := congrArg (pick i) h
  simpa only [map_sum,map_smul,pick_eq,map_zero,smul_eq_mul,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] using e

theorem Contact.killed {b : V} {u : r.pairSpace} (p : Contact r b u) (x : T) :
    vecMul b (r.physical b u x) = 0 := (p.thin x).2

def rowsAt (c d : V) : Mat4 →ₗ[ℂ] V × V := (atRow c).prod (atRow d)

namespace Family
variable (f : Family r) {c : V}

theorem zero_position (h : c ⬝ᵥ f.z = 1) {M : Mat4}
    (y : vecMul r.y M = 0) (a : vecMul f.a M = 0) (b : vecMul f.b M = 0)
    (x : vecMul c M = 0) : M = 0 := by
  apply Matrix.mulVec_injective
  funext v
  let z : perp r.y := ⟨f.z,f.line.yz⟩
  let w : perp r.y := ⟨M *ᵥ v,hitsY y v⟩
  have u : z ≠ 0 := fun e => f.line.nz (congrArg Subtype.val e)
  obtain ⟨t,e⟩ := Submodule.mem_span_singleton.mp
    (common_column r.g.toFrame.right_ne f.line.free f.line.tr u f.line.bz f.line.az
      (z := w) (hitsY b v) (hitsY a v))
  have k : t • f.z = M *ᵥ v := congrArg Subtype.val e
  have l : c ⬝ᵥ M *ᵥ v = 0 := hitsY x v
  rw [← k,dotProduct_smul,h,smul_eq_mul,mul_one] at l
  rw [← k,l,zero_smul,zero_mulVec]

theorem position_independent (h : c ⬝ᵥ f.z = 1) (t : ℂ) :
    LinearIndependent ℂ (fun i => rowsAt c f.b (f.response t i)) := by
  let K := (rowsAt c f.b).comp (r.physical (f.a+t • f.b) (f.u t))
  have j : Function.Injective K := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    apply (f.finite t).injective
    rw [map_zero]
    have b : vecMul f.b (r.physical (f.a+t • f.b) (f.u t) w) = 0 :=
      congrArg Prod.snd hw
    have a := (f.finite t).killed w
    rw [add_vecMul,smul_vecMul,b,smul_zero,add_zero] at a
    exact f.zero_position h (physical_at (f.finite t).physical w).1 a b (congrArg Prod.fst hw)
  exact slots_independent.map' K (LinearMap.ker_eq_bot.mpr j)

theorem limit_independent (h : c ⬝ᵥ f.z = 1) :
    LinearIndependent ℂ (fun i => rowsAt c (-f.a) (f.limit i)) := by
  let K := (rowsAt c (-f.a)).comp (r.physical f.b f.v)
  have j : Function.Injective K := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    apply f.inf.injective
    rw [map_zero]
    have a : vecMul (-f.a) (r.physical f.b f.v w) = 0 := congrArg Prod.snd hw
    rw [neg_vecMul,neg_eq_zero] at a
    exact f.zero_position h (physical_at f.inf.physical w).1 a (f.inf.killed w)
      (congrArg Prod.fst hw)
  exact slots_independent.map' K (LinearMap.ker_eq_bot.mpr j)

end Family

end Rank41.Poles

#print axioms Rank41.Poles.Family.position_independent
#print axioms Rank41.Poles.Family.limit_independent


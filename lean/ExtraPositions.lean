import ExtraCurve

/-! # Finite and limiting frames for the corrected family -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r}

namespace Arc
variable (f : Arc s)

variable {c : V}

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

theorem position_independent (p : Outside (flatWall r.F) r.y)
    (q : Outside (fillWall r.F) r.y) (h : c ⬝ᵥ f.z = 1) (t : ℂ) :
    LinearIndependent ℂ (fun i => Poles.rowsAt c f.b (f.response t i)) := by
  let K := (Poles.rowsAt c f.b).comp (s.H (f.a+t • f.b) (f.u t))
  have j : Function.Injective K := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    apply f.stable p q t
    rw [map_zero]
    have b : vecMul f.b (s.H (f.a+t • f.b) (f.u t) w) = 0 :=
      congrArg Prod.snd hw
    have a := f.killed t w
    rw [add_vecMul,smul_vecMul,b,smul_zero,add_zero] at a
    exact f.zero_position h (s.H_row f.trial.g.cov f.trial.ready (f.finite t) w).1 a b (congrArg Prod.fst hw)
  exact slots_independent.map' K (LinearMap.ker_eq_bot.mpr j)

theorem limit_independent (h : c ⬝ᵥ f.z = 1) :
    LinearIndependent ℂ (fun i => Poles.rowsAt c (-f.a) (f.limit i)) := by
  let K := (Poles.rowsAt c (-f.a)).comp (s.H f.b f.v)
  have j : Function.Injective K := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    apply f.inf.faithful f.base f.nv
    rw [map_zero]
    have a : vecMul (-f.a) (s.H f.b f.v w) = 0 := congrArg Prod.snd hw
    rw [neg_vecMul,neg_eq_zero] at a
    exact f.zero_position h (s.H_row f.trial.g.cov f.trial.ready f.base w).1 a
      (s.H_row f.trial.g.cov f.trial.ready f.base w).2
      (congrArg Prod.fst hw)
  exact slots_independent.map' K (LinearMap.ker_eq_bot.mpr j)

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.position_independent
#print axioms Rank41.Extra.Arc.limit_independent

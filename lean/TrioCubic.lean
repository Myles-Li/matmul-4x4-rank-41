import TrioIdentity

/-! # Linear consequences of the three by three minor -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}


open Filter

abbrev Functional := V →ₗ[ℂ] ℂ

structure Cubic (f g R S P Q U : Functional) : Prop where
  equation : ∀ b, f b * g b * U b = g b * R b * P b + f b * S b * Q b

namespace Cubic
variable {f g R S P Q U : Functional} (a : Cubic f g R S P Q U)
include a

theorem swap : Cubic g f S R Q P U := by
  constructor
  intro b
  rw [mul_comm (g b),a.equation,add_comm]

theorem vanish {x : V} (d : f x = 0) (b : R x ≠ 0) (p : P x ≠ 0) : g x = 0 := by
  have t := a.equation x
  rw [d,zero_mul,zero_mul,zero_mul,zero_mul,add_zero] at t
  exact (mul_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_right p)).resolve_right b

theorem linked {x : V} (d : f x = 0) (b : R x ≠ 0) (p : P x ≠ 0) :
    ∀ z, f z = 0 → g z = 0 := by
  intro z e
  obtain ⟨t,n,m⟩ := ((eventually_cofinite_ne (R z / R x)).and
    (eventually_cofinite_ne (P z / P x))).exists
  have j := a.vanish (x := z - t • x) (by rw [map_sub,map_smul,e,d,smul_zero,sub_zero])
    (by rw [map_sub,map_smul,smul_eq_mul];exact sub_ne_zero.mpr (fun q => n ((eq_div_iff b).mpr q.symm)))
    (by rw [map_sub,map_smul,smul_eq_mul];exact sub_ne_zero.mpr (fun q => m ((eq_div_iff p).mpr q.symm)))
  rwa [map_sub,map_smul,a.vanish d b p,smul_zero,sub_zero] at j

theorem other {y : V} (v : g y ≠ 0) (r : R y = 0) (s : S y = 0)
    {x : V} (d : f x = 0) (b : R x ≠ 0) (p : P x ≠ 0) : S x ≠ 0 := by
  intro n
  have j := a.vanish d b p
  have l := a.equation (y+x)
  have m := a.equation (y-x)
  simp only [map_add,map_sub,d,j,r,s,n,add_zero,sub_zero,zero_add,zero_sub,
    mul_zero,zero_mul] at l m
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (show (2:ℂ) ≠ 0 by norm_num) v) b) p
  have u := a.equation y
  rw [r,s,mul_zero,mul_zero,zero_mul,zero_mul,add_zero] at u
  linear_combination -l - m + 2 * u

theorem restrict {y : V} (u : f y ≠ 0) (v : g y ≠ 0) (r : R y = 0) (s : S y = 0)
    (t : Function.Surjective (R.prod S))
    {x : V} (d : f x = 0) (e : LinearMap.ker f ≤ LinearMap.ker g → S x = 0) :
    P x = 0 := by
  have aux {w} (l : f w = 0) (n : R w ≠ 0)
      (p : LinearMap.ker f ≤ LinearMap.ker g → S w = 0) : P w = 0 :=
    by_contra fun j => a.other v r s l n j (p (fun z h => a.linked l n j z h))
  by_cases b : R x = 0
  · obtain ⟨z,k⟩ := t (1,0)
    let w := z - (f z / f y) • y
    have j : f w = 0 := by
      rw [show w = _ - _ from rfl,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ u,sub_self]
    have m : R w = 1 := by
      unfold w
      rw [map_sub,map_smul,r,smul_zero,sub_zero];exact congrArg Prod.fst k
    have q : S w = 0 := by
      unfold w
      rw [map_sub,map_smul,s,smul_zero,sub_zero];exact congrArg Prod.snd k
    have p := aux (w := x+w) (by rw [map_add,d,j,add_zero]) (by rw [map_add,b,m];simp)
      (fun a => by rw [map_add,e a,q,add_zero])
    rwa [map_add,aux j (by rw [m];exact one_ne_zero) (fun _ => q),add_zero] at p
  exact aux d b e

end Cubic

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Cubic.linked
#print axioms Rank41.Radial.Quint.Cubic.other

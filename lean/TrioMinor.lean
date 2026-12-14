import TrioLimit

/-! # A three by three minor with two prescribed zeros -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}


abbrev ThreeValues := ℂ × ℂ × ℂ

theorem three_coords (f : ThreeValues →ₗ[ℂ] ℂ) (x y z : ℂ) :
    f (x,y,z) = x * f (1,0,0) + y * f (0,1,0) + z * f (0,0,1) := by
  have t : (x,y,z) = x • ((1,0,0) : ThreeValues) + y • ((0,1,0) : ThreeValues) +
      z • ((0,0,1) : ThreeValues) := by simp [Prod.smul_mk,Prod.mk_add_mk]
  rw [t,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]

theorem three_minor {X : Type} [AddCommGroup X] [Module ℂ X] {T : X →ₗ[ℂ] ThreeValues}
    (d : rk T ≤ 2) {l m p q a b c : ℂ}
    (u : (l,0,p) ∈ LinearMap.range T) (v : (0,m,q) ∈ LinearMap.range T)
    (w : (a,b,c) ∈ LinearMap.range T) : l*m*c = m*a*p + l*b*q := by
  have small : LinearMap.range T ≠ ⊤ := by
    intro g
    rw [rk,g,finrank_top,finrank_prod,finrank_prod,finrank_self] at d
    contradiction
  obtain ⟨x,n⟩ := Set.not_subset.mp (show ¬(⊤ : Submodule ℂ ThreeValues) ≤ LinearMap.range T
    from fun t => small (top_unique t))
  obtain ⟨f,nf,e⟩ := Submodule.exists_le_ker_of_notMem n.2
  have h : f (l,0,p) = 0 := e u
  have g : f (0,m,q) = 0 := e v
  have j : f (a,b,c) = 0 := e w
  rw [three_coords,zero_mul,add_zero] at h
  rw [three_coords,zero_mul,zero_add] at g
  rw [three_coords] at j
  by_contra t
  apply nf
  have z := sub_ne_zero.mpr t
  have i : f (1,0,0) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right z
    linear_combination (m*c-b*q)*h - m*p*j + b*p*g
  have o : f (0,1,0) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right z
    linear_combination (l*c-a*p)*g - l*q*j + a*q*h
  have k : f (0,0,1) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right z
    linear_combination l*m*j - m*a*h - l*b*g
  obtain ⟨x,y,z⟩ := x
  rw [three_coords,i,o,k]
  ring

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.three_minor

import ExtraStripe

/-! # Independence of the four tests forces proportional slices -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem proportional_cut {a d u v x y : ℂ} (h : a*x + d*y = 0) (k : u*x + v*y = 0)
    (z : a*v ≠ d*u) : x = 0 ∧ y = 0 := by
  have m := sub_ne_zero.mpr z
  exact ⟨(mul_eq_zero.mp (show (a*v - d*u)*x = 0 by linear_combination v*h - d*k)).resolve_left m,
    (mul_eq_zero.mp (show (a*v - d*u)*y = 0 by linear_combination a*k - u*h)).resolve_left m⟩

theorem stripe_cut {X : T} {w : V} {a d : ℂ}
    (h : rim r b X = a • w ∧ head X = d • w) :
    a * r.A (vecMulVec w r.y) + d * r.A (vecMulVec w b) = 0 ∧
    a * r.N (vecMulVec w r.y) + d * r.N (vecMulVec w b) = 0 := by
  have m := panel_cut (r := r) (b := b) X
  have z : X.1 = d • w := h.2
  rw [rim_eq,h.1,z,smul_vecMulVec,smul_vecMulVec,map_add,map_add,map_smul,map_smul,
    map_smul,map_smul] at m
  exact m

theorem pivot_ratio {a d u v : ℂ} (h : a ≠ 0 ∨ d ≠ 0) (e : a*v = d*u) :
    ∃ c : ℂ, u = c*a ∧ v = c*d := by
  rcases h with h|h
  · exact ⟨u/a,(div_mul_cancel₀ _ h).symm,by field_simp; linear_combination e⟩
  exact ⟨v/d,by field_simp; linear_combination -e,(div_mul_cancel₀ _ h).symm⟩

theorem pair_ext (p : r.Normal b) {x y : T}
    (a : rim r b x = rim r b y) (d : head x = head y) : x = y := by
  apply r.panel_inj p.1
  rw [rim_eq,rim_eq,a,show x.1 = y.1 from d]

theorem InStripe.parallel (p : r.Normal b) (f : Four r b) {C : Mat4} {X Y : Fin 4 → T}
    (m : InStripe r b C X) (n : InStripe r b C Y) (z : X ≠ 0) :
    ∃ c : ℂ, Y = c • X := by
  obtain ⟨a,d,h⟩ := m
  obtain ⟨u,v,k⟩ := n
  have w : a ≠ 0 ∨ d ≠ 0 := by
    by_contra! g
    apply z
    funext i
    apply pair_ext p
    · rw [(h i).1,g.1,zero_smul,Pi.zero_apply,map_zero]
    rw [(h i).2,g.2,zero_smul,Pi.zero_apply,map_zero]
  have t : a*v = d*u := by
    by_contra l
    apply z
    funext i
    have g := stripe_cut (h i)
    have o := stripe_cut (k i)
    have A := proportional_cut g.1 o.1 l
    have N := proportional_cut g.2 o.2 l
    have e := f _ A.1 N.1 A.2 N.2
    apply pair_ext p
    · rw [(h i).1,e,smul_zero,Pi.zero_apply,map_zero]
    rw [(h i).2,e,smul_zero,Pi.zero_apply,map_zero]
  obtain ⟨c,rfl,rfl⟩ := pivot_ratio w t
  refine ⟨c,?_⟩
  funext i
  apply pair_ext p
  · rw [(k i).1,Pi.smul_apply,map_smul,(h i).1,smul_smul]
  rw [(k i).2,Pi.smul_apply,map_smul,(h i).2,smul_smul]

end Rank41.Extra

#print axioms Rank41.Extra.InStripe.parallel

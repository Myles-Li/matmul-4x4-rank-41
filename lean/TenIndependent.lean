import TenRelations

/-! # Independence of the ten relations -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


open MvPolynomial

def vanishes (a : Duo) (x : V) := eval x a.1 = 0 ∧ eval x a.2 = 0

theorem vanish_minor {a : Duo} {x : V} (h : vanishes a x) (b : Duo) :
    eval x (minor a b) = 0 := by
  simp only [minor,map_sub,map_mul,h.1,h.2,zero_mul,sub_zero]

theorem constant_zero {f : Ring4} (h : f ∈ forms 0) {x : V} (w : eval x f = 0) :
    f = 0 := by
  have m : f = C (coeff 0 f) := by
    rw [← MvPolynomial.totalDegree_eq_zero_iff_eq_C,
      MvPolynomial.totalDegree_zero_iff_isHomogeneous]
    exact h
  rw [m,eval_C] at w
  rw [m,w,map_zero]

def detects (x : V) (a b c : Duo) : Prop :=
  eval x (minor a b) = 0 → eval x (minor a c) = 0 → eval x (minor b c) = 0 → False

namespace Equations
variable (e : Equations)

structure Good : Prop where
  left : ∃ x, vanishes e.f x ∧ detects x e.g e.q e.p
  right : ∃ x, vanishes e.g x ∧ detects x e.f e.q e.p
  free : minor e.f e.g ≠ 0

theorem relations_inj (d : e.Good) {w : Duo × Duo} (h : w ∈ sources 0)
    (l : e.relations w = 0) : w = 0 := by
  have a := congrArg (fun z : Duo × Duo => z.1.1) l
  have b := congrArg (fun z : Duo × Duo => z.1.2) l
  have c := congrArg (fun z : Duo × Duo => z.2.1) l
  have j := congrArg (fun z : Duo × Duo => z.2.2) l
  simp only [relations,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_zero,Prod.snd_zero] at a b c j
  have w1 : w.2.1 = 0 := by
    obtain ⟨x,z,m⟩ := d.right
    have fg : eval x (minor e.f e.g) = 0 := by
      simp only [minor,map_sub,map_mul,z.1,z.2,mul_zero,sub_zero]
    have u := congrArg (eval x) a
    have i := congrArg (eval x) c
    have k := congrArg (eval x) j
    simp only [map_add,map_sub,map_mul,map_zero,fg,vanish_minor z,mul_zero,
      zero_add,add_zero,sub_zero,zero_sub,neg_eq_zero] at u i k
    apply constant_zero h.2.1 (x := x)
    by_contra n
    exact m ((mul_eq_zero.mp k).resolve_left n) ((mul_eq_zero.mp i).resolve_left n)
      ((mul_eq_zero.mp u).resolve_left n)
  have w2 : w.2.2 = 0 := by
    obtain ⟨x,z,m⟩ := d.left
    have u := congrArg (eval x) b
    have i := congrArg (eval x) c
    have k := congrArg (eval x) j
    simp only [map_add,map_sub,map_mul,map_zero,vanish_minor z,mul_zero,
      zero_add,add_zero,sub_zero,zero_sub,neg_eq_zero] at u i k
    apply constant_zero h.2.2 (x := x)
    by_contra n
    exact m ((mul_eq_zero.mp k).resolve_left n) ((mul_eq_zero.mp i).resolve_left n)
      ((mul_eq_zero.mp u).resolve_left n)
  simp only [w1,w2,zero_mul,sub_zero,add_zero] at c j
  exact Prod.ext (Prod.ext ((mul_eq_zero.mp c).resolve_right d.free)
    ((mul_eq_zero.mp j).resolve_right d.free)) (Prod.ext w1 w2)

end Equations

end Rank41.Ten

#print axioms Rank41.Ten.constant_zero
#print axioms Rank41.Ten.Equations.relations_inj

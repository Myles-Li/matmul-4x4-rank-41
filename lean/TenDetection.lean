import TenNoSample

/-! # Detection by three equations when the fourth vanishes -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


open MvPolynomial

theorem hyperplane_zero (y : V) (f : binary 1) :
    ∃ x, x ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ vanishes f.val x := by
  obtain ⟨⟨a,b⟩,rfl⟩ := line_onto f
  obtain ⟨x,h,k,l,n⟩ := common_zero_three (dotLeft y) (dotLeft a) (dotLeft b)
  exact ⟨x,n,h,(letter_eval a x).trans k,(letter_eval b x).trans l⟩

theorem zero_value {x : V} {u : Duo} (v : vanishes u x) (s : Two) : value x s u = 0 := by
  rw [value_at,v.1,v.2,mul_zero,mul_zero,add_zero]

theorem three_detect {x : V} {a b c : Duo}
    (h : ∀ s : Two, s ≠ 0 → value x s a = 0 → value x s b = 0 → value x s c = 0 → False) :
    detects x a b c := by
  intro u v w
  let rot (l : Duo) : Two := (-eval x l.2,eval x l.1)
  have eq (l m : Duo) : value x (rot l) m = eval x (minor l m) := by
    simp only [rot,value_at,minor,map_sub,map_mul]
    ring
  have self (l : Duo) : value x (rot l) l = 0 := by
    rw [eq,minor,mul_comm,sub_self,map_zero]
  have inv (l m : Duo) : value x (rot l) m = -(eval x (minor m l)) := by
    rw [eq,minor,minor,map_sub,map_sub,map_mul,map_mul,map_mul,map_mul]
    ring
  have all (s : Two) (i : value x s a = 0) (j : value x s b = 0) (k : value x s c = 0) :
      s = 0 := Classical.byContradiction fun n => h s n i j k
  have z₁ := all (rot a) (self a) (eq a b |>.trans u) (eq a c |>.trans v)
  have z₂ := all (rot b) (by rw [inv,u,neg_zero]) (self b) (eq b c |>.trans w)
  have z₃ := all (rot c) (by rw [inv,v,neg_zero]) (by rw [inv,w,neg_zero]) (self c)
  apply h e₀ (by simp)
  · simpa [value_at,rot] using congrArg Prod.snd z₁
  · simpa [value_at,rot] using congrArg Prod.snd z₂
  · simpa [value_at,rot] using congrArg Prod.snd z₃

theorem Table.good {d : Chart t} (p : Table d) : p.equations.Good := by
  refine ⟨?_,?_,d.free p.lines⟩
  · obtain ⟨x,n,y,v⟩ := hyperplane_zero r.y p.a
    refine ⟨x,v,three_detect (fun s m g q w => d.no_sample n m y
      (p.inside (Equations.root (zero_value v s) g q w)))⟩
  obtain ⟨x,n,y,v⟩ := hyperplane_zero r.y p.b
  refine ⟨x,v,three_detect (fun s m f q w => d.no_sample n m y
    (p.inside (Equations.root f (zero_value v s) q w)))⟩

end Rank41.Ten

#print axioms Rank41.Ten.three_detect
#print axioms Rank41.Ten.Table.good

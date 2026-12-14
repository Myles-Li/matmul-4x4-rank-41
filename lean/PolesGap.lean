import PolesQuad
import PolesCubic

/-! # The six pairwise differences each vanish at a separate parameter -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {r : Radial 40} {s : Finset (Fin 40)} {f : Family r}

open Pencil


namespace Quad
variable (q : Quad f s)

def slot (i j : Fin 4) : Indices 40 := (q.d,q.j i,q.j j)
def gap (i j : Fin 4) (t : ℂ) := deltas r (q.slot i j) (f.a+t • f.b)

theorem gap_self (i : Fin 4) (t : ℂ) : q.gap i i t = 0 := sub_self _

theorem gap_swap (i j : Fin 4) (t : ℂ) : q.gap i j t = - q.gap j i t :=
  (neg_sub _ _).symm

variable {i j k l : Fin 4}

theorem hit (h : i ≠ j) : ∃ x, deltas r (q.slot i j) x ≠ 0 := by
  obtain ⟨x,a,v⟩ := q.shift (Pi.single i 1)
  refine ⟨x,?_⟩
  change measure r q.d (q.j i) x - measure r q.d (q.j j) x ≠ 0
  simp [v,h.symm]

theorem prescribed (h : i ≠ j) (m : i ≠ k ∧ i ≠ l ∨ j ≠ k ∧ j ≠ l) :
    ∃ x, deltas r (q.slot i j) x ≠ 0 ∧ deltas r (q.slot k l) x = 0 := by
  rcases m with ⟨u,v⟩|⟨u,v⟩
  · obtain ⟨x,a,w⟩ := q.shift (Pi.single i 1)
    refine ⟨x,?_⟩
    simp [deltas,slot,w,h.symm,u.symm,v.symm]
  · obtain ⟨x,a,w⟩ := q.shift (Pi.single j 1)
    refine ⟨x,?_⟩
    simp [deltas,slot,w,h,u.symm,v.symm]

theorem cross (h : i ≠ j) (b : k ≠ l) (m : i ≠ k ∧ i ≠ l ∨ j ≠ k ∧ j ≠ l)
    (t : ℂ) (z : q.gap i j t = 0) : q.gap k l t ≠ 0 :=
  f.line.separation.cross (q.prescribed h m) (q.hit b) t z

theorem factor (h : i ≠ j) : LinearFactor (q.gap i j) := by
  refine ⟨deltas r (q.slot i j) f.a,_,f.line.separation.lead _ (q.hit h),fun t => ?_⟩
  rw [gap,map_add,map_smul,smul_eq_mul]

end Quad

end Rank41.Poles

#print axioms Rank41.Poles.Quad.cross
#print axioms Rank41.Poles.Quad.factor


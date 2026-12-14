import PolesQuad
import PolesCubic

/-! # A four-label calculation for either type of polynomial section -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil
variable {r : Radial 40} {s : Finset (Fin 40)}

structure Trajectory (r : Radial 40) where
  a : V
  b : V
  z : V
  u : ℂ → r.pairSpace
  v : r.pairSpace
  d : ℕ
  line : Line r a b z
  curve : Runs u d v
  degree : 3 ≤ d

def Trajectory.component (f : Trajectory r) (i : Fin 40) (x : ℂ) := word r (f.u x) i

theorem Trajectory.component_runs (f : Trajectory r) (i : Fin 40) :
    Runs (f.component i) f.d (word r f.v i) :=
  (f.curve.map (word r)).map (LinearMap.proj i)

def Trajectory.Pays (f : Trajectory r) (s : Finset (Fin 40)) (m : ℕ) : Prop :=
  ∃ (p : Row r s) (g : ℂ → ℂ) (e : ℂ), Runs g m e ∧ e ≠ 0 ∧
    ∀ a, ∃ i : Fin 40, p.weight i ≠ 0 ∧ DivAt g (f.component i) a

structure Quartet (f : Trajectory r) (s : Finset (Fin 40)) where
  p : Row r s
  test : ∀ (t : ℂ) (x y : T), pairing p.C (syn r (f.u t)
    (read r (r.panel (f.a+t • f.b) x) * read r (r.panel (f.a+t • f.b) y))) = 0
  j : Fin 4 ≃ ↥s
  d : Fin 4
  regular : word r f.v (j 0) ≠ 0
  good : ∀ i : Fin 4, p.weight (j i) ≠ 0
  shift : ∀ w : Fin 4 → ℂ, ∃ (y : V) (a : ℂ), ∀ i, measure r d (j i) y = w i + a

theorem quartet_exists (f : Trajectory r) (cov : r.Covered)
    (e : Eligible (entries r.A) (entries r.N)) (four : s.card = 4) (p : Row r s)
    (label : ∃ i : ↥s, word r f.v i ≠ 0)
    (test : ∀ (t : ℂ) (x y : T), pairing p.C (syn r (f.u t)
      (read r (r.panel (f.a+t • f.b) x) * read r (r.panel (f.a+t • f.b) y))) = 0) :
    Nonempty (Quartet f s) := by
  obtain ⟨i,n⟩ := label
  let a : Fin 4 ≃ ↥s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,four])).symm
  let j := (Equiv.swap 0 (a.symm i)).trans a
  have hj : j 0 = i := by simp [j]
  obtain ⟨d,nd⟩ : ∃ d, p.c d ≠ 0 := by
    by_contra! k
    exact p.nc (funext k)
  refine ⟨⟨p,test,j,d,by rw [hj]; exact n,fun k => p.weight_ne cov e four (j k),?_⟩⟩
  intro w
  obtain ⟨y,z,h⟩ := p.prescribe cov e four nd (w ∘ j.symm)
  exact ⟨y,z,fun k => by simpa only [Function.comp_apply,j.symm_apply_apply] using h (j k)⟩


variable {f : Trajectory r}

namespace Quartet
variable (q : Quartet f s)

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

end Quartet

end Rank41.Poles

#print axioms Rank41.Poles.quartet_exists
#print axioms Rank41.Poles.Quartet.cross

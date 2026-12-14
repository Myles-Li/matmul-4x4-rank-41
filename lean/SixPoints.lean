import StableNodes

/-! # Six row directions depending only on the original output coefficients -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


def hasRow (F : Square ℂ (Fin n)) (s : Finset (Fin n)) (v : V) : Prop :=
  v ≠ 0 ∧ ∃ C ∈ testsOn F s, ∃ z : V, vecMul z C = v

open scoped Classical

def rowChoice (F : Square ℂ (Fin n)) (s : Finset (Fin n)) : V :=
  if p : ∃ v, hasRow F s v then p.choose else 0

theorem rowChoice_spec {F : Square ℂ (Fin n)} {s : Finset (Fin n)}
    {C : Mat4} (h : C ∈ testsOn F s) (nc : C ≠ 0) : hasRow F s (rowChoice F s) := by
  obtain ⟨z,hz⟩ := detect_row nc
  have p : ∃ v, hasRow F s v := ⟨_,hz,C,h,z,rfl⟩
  rw [rowChoice,dif_pos p]
  exact p.choose_spec

structure Six (a : Fin 6 → V) where
  t : Fin 6 → ℂ
  distinct : Function.Injective t
  nz : ∀ i, a i ≠ 0
  law : ∀ i, ∀ u v, (u,v) ∈ r.E → a i ⬝ᵥ v = t i * (a i ⬝ᵥ u)
  frame : Fin 4 → V
  chain : r.RowChain frame
  many : 7 ≤ finrank ℂ r.pairSpace

theorem six_fixed (g : r.Strong) (m : n ≤ 40) (gr : r.Graph)
    (d : finrank ℂ r.H = 3) (e : finrank ℂ r.E = 3) (j : finrank ℂ r.J ≤ 5)
    (f : 7 ≤ finrank ℂ r.pairSpace) (o : Ordinary r.F r.y) (two : r.I.card = 2) :
    ∃ s : Fin 6 → Finset (Fin n), Nonempty (r.Six (rowChoice r.F ∘ s)) := by
  have w := r.window_size g.cov e j
  have l : r.thirdPanel ≤ r.firstPanel := fun _ h => h.1.1
  have stable (C) (h : C ∈ r.thirdPanel) := r.seven_stable g (by omega) gr d e j f h
  obtain ⟨t,nt,b⟩ := r.count_nodes (r.node_bound m two o f) 6 _ l stable (by omega)
  let s := r.groupAt ∘ t
  let a := rowChoice r.F ∘ s
  have p (i) : hasRow r.F (s i) (a i) := by
    obtain ⟨C,_,c,u⟩ := b i
    exact rowChoice_spec c u
  obtain ⟨h,c⟩ := r.four_rows gr d f
  refine ⟨s,⟨⟨t,nt,fun i => (p i).1,?_,h,c,f⟩⟩⟩
  intro i u v z
  obtain ⟨M,hM,b',e'⟩ := (p i).2
  change a i ⬝ᵥ v = t i * (a i ⬝ᵥ u)
  have k := r.kill_diff g.cov (μ := t i) hM z
  rw [← e',← sub_eq_zero,← smul_eq_mul,← dotProduct_smul,← dotProduct_sub,
    ← dotProduct_mulVec,k,dotProduct_zero]

end Rank41.Radial

#print axioms Rank41.Radial.six_fixed

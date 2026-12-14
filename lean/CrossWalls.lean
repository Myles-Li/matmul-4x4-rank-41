import EdgeCrossing

/-! # One possible exceptional direction among the spectral points -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


variable {K : End ℂ V} {v w : V} {c : ℂ}

def crossWalls (F : Square ℂ (Fin n)) (p : Finset (Fin n) × Fin n × Fin n) : Submodule ℂ V where
  carrier := {z | ∀ C ∈ testsOn F p.1, ∀ u : V,
    F.left p.2.1 (vecMulVec (F.output p.2.2 *ᵥ vecMul u C) z) = 0}
  zero_mem' := fun C _ u => by rw [vecMulVec_zero,map_zero]
  add_mem' := fun a b C h u => by rw [vecMulVec_add,map_add,a C h,b C h,add_zero]
  smul_mem' := fun t _ a C h u => by rw [vecMulVec_smul,map_smul,a C h,smul_zero]

def FixedAt (c : ℂ) := ∀ z, r.A (vecMulVec (r.theta c) z) = 0

theorem exceptional_unique {d : ℂ} (u : r.FixedAt c) (v : r.FixedAt d) : c = d := by
  have m := u r.c
  have h := v r.c
  rw [theta,sub_vecMulVec,smul_vecMulVec,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at m h
  exact mul_right_cancel₀ r.g.step (m.symm.trans h)

theorem chosen_normal (g : r.Covered) (f : r.H = ⊤) (k : r.RowAction K)
    (d : finrank ℂ r.J ≤ finrank ℂ r.E + 2) (v0 : K v = c • v) :
    ∃ z, z ≠ (0 : V) ∧ vecMulVec z v ∈ r.nodes c := by
  have m := r.root_limit k v0
  have a := ann_dim (LinearMap.range (r.onTest v))
  unfold rk at m
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show ann (LinearMap.range (r.onTest v)) ≠ ⊥ from fun e => by rw [e,finrank_bot] at a; omega)
  exact ⟨z,nz,r.root_read g f k v0 hz⟩

theorem cross_zero (g : r.Covered) (f : r.H = ⊤) (k : r.RowAction K)
    (d : finrank ℂ r.J ≤ finrank ℂ r.E + 2) (a : 3 ≤ rk (r.onTest v))
    (o : Outside (crossWalls r.F) r.y)
    (v0 : K v = c • v) {t : ℂ} (w0 : K w = t • w) (ct : c ≠ t) (move : ¬r.FixedAt t)
    {i} (hi : i ∉ r.I) (e : r.ratio i = c) : r.F.output i *ᵥ w = 0 := by
  let l := (r.groupAt t,r.i,i)
  have atY : r.y ∈ crossWalls r.F l := by
    intro C hC u
    obtain ⟨b,bw⟩ := Submodule.mem_span_singleton.mp (r.crossing g f k d a v0
      (r.supported_eigen g f k hC u) ct hi e)
    change r.A (vecMulVec (r.F.output i *ᵥ vecMul u C) r.y) = 0
    rw [← bw,smul_vecMulVec,map_smul,r.blank_ratio t r.i
      (r.includes_anchors t (r.ij_subset (by simp))),smul_zero]
  obtain ⟨z,nz,hz⟩ := r.chosen_normal g f k d w0
  obtain ⟨u,hu⟩ := normalized_dot nz
  obtain ⟨b,bw⟩ := Submodule.mem_span_singleton.mp (r.crossing g f k d a v0 w0 ct hi e)
  by_cases h : b = 0
  · rw [← bw,h,zero_smul]
  exfalso
  apply move
  intro q
  have m : q ∈ crossWalls r.F l := (o l atY).ge Submodule.mem_top
  have b' : r.A (vecMulVec (r.F.output i *ᵥ vecMul u (vecMulVec z w)) q) = 0 := m _ hz u
  rw [vecMul_vecMulVec,dotProduct_comm u z,hu,one_smul,← bw,smul_vecMulVec,map_smul] at b'
  exact (smul_eq_zero.mp b').resolve_left h

end Rank41.Radial

#print axioms Rank41.Radial.cross_zero

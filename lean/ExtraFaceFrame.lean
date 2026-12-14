import ExtraCenter

/-! # A basis for the four constrained panel directions -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s)

noncomputable def frame := Module.finBasisOfFinrankEq ℂ (perp p.c) (perp_dim p.nc)

def axis : Fin 4 → T :=
  Fin.cons (slot 5) (fun i : Fin 3 => ((p.frame i).val,0,0))

def base (b : V) : Fin 4 → T := p.aim b ∘ p.axis

def depth : Fin 4 → ℕ := Fin.cons 0 (fun _ : Fin 3 => 1)

theorem axis_zero (i : Fin 4) : p.c ⬝ᵥ (p.axis i).1 = 0 := by
  cases i using Fin.cases with
  | zero =>
    change p.c ⬝ᵥ head (slot 5) = 0
    rw [low_slot _ (by decide),dotProduct_zero]
  | succ i => exact (p.frame i).property

theorem base_zero (t : Trial r s) (e : Eligible (entries r.A) (entries r.N)) (b : V)
    (i : Fin 4) : vecMul p.c (r.panel b (p.base b i)) = 0 :=
  p.pointed t e _ (p.axis_zero i)

theorem base_head (i : Fin 4) : head (p.base b i) = head (p.axis i) := by
  rw [base,Function.comp_apply,aim_at,map_sub,map_smul,low_slot _ (by decide),smul_zero,sub_zero]

theorem base_independent (b : V) : LinearIndependent ℂ (p.base b) := by
  rw [Fintype.linearIndependent_iff]
  intro w a
  have l := congrArg head a
  rw [map_sum,map_zero] at l
  simp_rw [map_smul,p.base_head] at l
  rw [Fin.sum_univ_succ] at l
  change w 0 • head (slot 5) + ∑ i : Fin 3, w i.succ • (p.frame i).val = 0 at l
  rw [low_slot _ (by decide),smul_zero,zero_add] at l
  have v := Fintype.linearIndependent_iff.mp
    (p.frame.linearIndependent.map' (perp p.c).subtype (perp p.c).ker_subtype)
    (fun i => w i.succ) l
  rw [Fin.sum_univ_succ] at a
  simp only [v,zero_smul,Finset.sum_const_zero,add_zero] at a
  have j := congrArg (pick 5) a
  change pick 5 (w 0 • p.aim b (slot 5)) = pick 5 0 at j
  rw [map_smul,aim_at,map_sub,map_smul,map_zero,pick_eq,pick_eq] at j
  simp at j
  intro i
  cases i using Fin.cases with
  | zero => exact j
  | succ i => exact v i

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.base_independent
#print axioms Rank41.Extra.Face.base_zero

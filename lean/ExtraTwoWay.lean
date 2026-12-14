import ExtraMatch

/-! # Two surviving relations force precisely two first directions -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

namespace Double
variable (q : Double s b B)
include q


theorem onto (h : finrank ℂ r.E < finrank ℂ r.pairSpace) :
    Function.Surjective (r.slice b) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := r.E)
  have e := (r.slice b).finrank_range_add_finrank_ker
  have a : finrank ℂ (LinearMap.ker (r.slice b)) = 1 := q.pt.dim
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (by omega)

theorem two_way (k : s.Moves b) (h : finrank ℂ r.E < finrank ℂ r.pairSpace) :
    ∃ i ∈ s.block, ∃ j ∈ s.block, q.slope i ≠ q.slope j ∧
      ∀ t ∈ s.block, q.slope t = q.slope i ∨ q.slope t = q.slope j := by
  rcases q.alternatives with ⟨a,p⟩|u
  · obtain ⟨A,v⟩ := q.form
    let L := A - a • q.channel
    have y : Aligned q (fun i => a + q.slope i) L := by
      refine ⟨p,?_⟩
      intro i m
      unfold L
      rw [v i m,add_smul]
      abel
    obtain ⟨Q,m,one,e⟩ := q.realize a 1
    have z (i) : Q (coord i) = 0 := by
      apply q.pt.faithful q.m q.nb
      rw [map_zero]
      apply Matrix.vecMul_injective
      funext c
      obtain ⟨C,w⟩ := q.onto h (-r.slice c B)
      have t : r.slice b C + r.slice c B = 0 := by rw [w,neg_add_cancel]
      simp only [vecMul_zero]
      exact q.detect m t (q.aligned_fit k a y m one e t) i
    have l : Q q.channel = 0 := by
      rw [← head_expansion q.channel (s.radial_zero),map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul,z,smul_zero]
    rw [l,map_zero] at one
    exact (zero_ne_one one).elim
  exact u

end Double

end Rank41.Extra

#print axioms Rank41.Extra.Double.two_way

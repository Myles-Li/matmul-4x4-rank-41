import RadialGraph
import RadialAlternating
import InnerSection

/-!
# Excluding length 35
The two radial word spaces force at least seven paired inputs.
Three simultaneous tangents force the paired input space to be
a complete block or to meet an eigenline. The latter is impossible,
and the former loses too many second-read ranks on a rectangle.
-/

noncomputable section
namespace Rank41
open Matrix Module Incidence
namespace Radial
variable {n : ℕ} (r : Radial n)

theorem active_nonzero (k : Fin n) (hk : k ∉ r.I) : r.F.left k r.X ≠ 0 :=
  fun z => hk ((mem_zeros _ _).mpr z)

theorem full_exclusion (two : r.I.card = 2)
    (gr : r.Graph) (hr : 3 ≤ finrank ℂ r.H)
    (full : 3 * finrank ℂ r.H ≤ finrank ℂ r.pairSpace) : 44 ≤ n := by
  obtain ⟨Z,hZ⟩ := r.lift_exists gr
  suffices 48 ≤ Fintype.card (Fin n) + 2*r.I.card by
    rw [Fintype.card_fin,two] at this
    omega
  apply section_rank_sum r.F r.correct r.g.toFrame.right_ne
  intro k hk
  let μ := r.F.left k r.P / r.F.left k r.X
  let L := Z - μ • r.H.subtype
  refine ⟨LinearMap.range L,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj (r.full_injective gr full Z hZ μ)]
    exact hr
  · intro z hz t ht
    obtain ⟨w,rfl⟩ := ht
    have pair := r.outer_mate gr (r.block_mem full hz w) (hZ w)
    have eq := congrFun pair k
    rw [send_apply,send_apply] at eq
    change evalRow (r.F.right k) z (Z w - μ • w.val) = 0
    rw [map_sub,map_smul,smul_eq_mul,evalRow_apply,evalRow_apply,sub_eq_zero]
    apply mul_left_cancel₀ (r.active_nonzero k hk)
    rw [← mul_assoc,show μ = r.F.left k r.P / r.F.left k r.X from rfl,mul_div_cancel₀ _ (r.active_nonzero k hk)]
    exact eq

theorem exclude35 (r : Radial 35) : False := by
  have few := few_zeros r.correct r.g (by simp)
  have ct := silent_count r.correct r.g (show r.I.card < 4 from Nat.lt_succ_of_le few) r.silent
  rw [Fintype.card_fin] at ct
  have two : r.I.card = 2 := le_antisymm (by omega) r.size
  have a := r.dim_pair_le
  have b := r.dimJ
  have c := r.dim_H_D
  have d := r.quotient_dim
  have e := r.commutator_bound
  have h : 3 ≤ finrank ℂ r.H := by omega
  have gr : r.Graph := r.graph_of_dim (r.covers two) (by omega)
  have bound := r.graph_cap gr
  have full : 3 * finrank ℂ r.H ≤ finrank ℂ r.pairSpace := by omega
  have abs := r.full_exclusion two gr h full
  omega

end Radial

theorem lower36 : LowerBound ℂ 36 := by
  apply (lower_iff 35).mpr
  intro F h _
  obtain ⟨r,_⟩ := Radial.choose F h (by decide)
  exact r.exclude35

theorem rational36 :
    ∀ r, OMA.S_aist_rank_4x4_matrix_multiplication_char0.HasRankDecomposition r → 36 ≤ r :=
  catalogue_of_complex lower36

end Rank41

#print axioms Rank41.Radial.full_exclusion
#print axioms Rank41.lower36
#print axioms Rank41.rational36

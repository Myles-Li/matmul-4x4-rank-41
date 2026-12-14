import AllRows
import TightProjection
import RowDifference
import Lower36

/-! # Testing a single diagonal group -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


open scoped Classical

def testsOn (F : Square ℂ (Fin n)) (s : Finset (Fin n)) : Submodule ℂ Mat4 where
  carrier := {C | ∀ i ∉ s, pairing (F.output i) C = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun ha hb i hi => by rw [map_add,ha i hi,hb i hi,add_zero]
  smul_mem' := fun c _ ha i hi => by rw [map_smul,ha i hi,smul_zero]

def groupAt (μ : ℂ) := Finset.univ.filter fun i => i ∈ r.I ∨ r.ratio i = μ
abbrev nodes (μ : ℂ) := testsOn r.F (r.groupAt μ)

theorem node_iff (μ : ℂ) (C : Mat4) : C ∈ r.nodes μ ↔
    ∀ i ∉ r.I, pairing (r.F.output i) C ≠ 0 → r.ratio i = μ := by
  simp only [nodes,testsOn,Submodule.mem_mk,AddSubmonoid.mem_mk,AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq,groupAt,Finset.mem_filter,Finset.mem_univ,true_and,not_or]
  exact ⟨fun h i a b => by_contradiction fun e => b (h i ⟨a,e⟩),
    fun h i a => by_contradiction fun e => a.2 (h i a.1 e)⟩

theorem pair_out (C : Mat4) (w : Word ℂ (Fin n)) :
    pairing C (out r.F w) = ∑ i, w i * pairing (r.F.output i) C := by
  change pairing C (∑ i, w i • r.F.output i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,pairing_swap]

theorem kill_diff (g : r.Covered) {μ : ℂ} {C : Mat4} (h : C ∈ r.nodes μ)
    {u v : V} (p : (u,v) ∈ r.E) : C *ᵥ (v - μ • u) = 0 := by
  apply dot_tests
  intro z
  obtain ⟨w,a,b,c⟩ := p z (Or.inr g)
  have e : pairing C (r.decode r.P w) = μ * pairing C (out r.F w) := by
    rw [decode,LinearMap.comp_apply,pair_out,pair_out,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change r.ratio i * w i * _ = _
    by_cases s : i ∈ r.I
    · simp [a i s]
    by_cases t : pairing (r.F.output i) C = 0
    · simp [t]
    rw [(r.node_iff _ _).mp h i s t,mul_assoc]
  rw [← pairing_outer,vecMulVec_sub,vecMulVec_smul,map_sub,map_smul,smul_eq_mul,
    ← b,← c,e,sub_self]

def gapInput (μ : ℂ) := r.mate - μ • r.pairSpace.subtype

theorem gap_inj (μ : ℂ) : Function.Injective (r.gapInput μ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro B h
  have eq : r.mate B = μ • B.val := sub_eq_zero.mp h
  by_contra bad
  have nb : B.val ≠ 0 := fun t => bad (Subtype.ext t)
  apply no_scalar r.correct r.g.detects r.pure.independent _ nb μ
  rw [← r.mate_eq B,eq,map_smul]

theorem gap_active {μ : ℂ} (B : r.pairSpace) {i : Fin n} (hi : i ∉ r.I)
    (e : r.ratio i = μ) : r.F.right i (r.gapInput μ B) = 0 := by
  have a := congrFun (r.mate_eq B) i
  rw [send_apply,send_apply] at a
  change r.F.right i (r.mate B - μ • B.val) = 0
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero]
  apply mul_left_cancel₀ (r.active_nonzero i hi)
  rw [a,← mul_assoc,← e,ratio,mul_div_cancel₀ _ (r.active_nonzero i hi)]

end Rank41.Radial

#print axioms Rank41.Radial.kill_diff
#print axioms Rank41.Radial.gap_active

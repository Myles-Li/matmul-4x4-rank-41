import ExtraNull
import ExtnFourteen

/-! # Avoiding a prescribed line in the simultaneous kernel -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


namespace Split
variable (s : Split r)

def Away (b : V) :=
  ∀ M : firstDomain r, (∀ B ∈ r.onPlane b, product r M B ∈ line s.k) → M = 0

theorem away (g : r.Covered) (no : ¬ r.HasPair)
    (more : finrank ℂ r.E < finrank ℂ r.pairSpace) {P : V → Prop} (gen : General P) :
    ∃ b, P b ∧ s.Away b := by
  by_contra! ng
  obtain ⟨a,b,hb,fb,tr,e,all⟩ := faithful_line r g no gen
  have nk : line s.k ≠ ⊥ := fun h => by
    have z := Submodule.span_singleton_eq_bot.mp h
    have t := s.one
    rw [z,map_zero] at t
    exact zero_ne_one t
  apply no_fixed_target (rows r) (0 : V →ₗ[ℂ] firstDomain r →ₗ[ℂ] ℂ)
    (product r) (line s.k) nk a b
  · intro x ka kb
    exact transverse_zero r no fb tr kb ka
  · intro w hw M nM _ B nB hB
    rcases hw with rfl | ⟨t,rfl⟩
    · exact e M nM B nB hB
    exact all t M nM B nB hB
  filter_upwards [general_plus gen hb a] with t ht
  have bad := ng _ ht
  unfold Away at bad
  push Not at bad
  obtain ⟨M,k,n⟩ := bad
  have h := r.dim_onPlane (a+t • b)
  have pos : 1 ≤ finrank ℂ (r.onPlane (a+t • b)) := by omega
  exact ⟨(line_le _).trans pos,M,n,rfl,k⟩

theorem regular (s : Split r) : General (fun b => s.K b ≠ 0 ∨ s.K = 0) := by
  by_cases m : s.K = 0
  · exact ⟨⟨0,Or.inr m⟩,fun _ _ _ => Eventually.of_forall (fun _ => Or.inr m)⟩
  simp only [m,or_false]
  exact proper (LinearMap.ker s.K) (fun h => m (LinearMap.ker_eq_top.mp h))

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.away
#print axioms Rank41.Extra.Split.regular

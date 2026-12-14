import ExtraCommon

/-! # Two saturation cases at a putative jump -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

theorem narrow_case (a : Trial r s) (live : Disjoint r.I J) (off : Disjoint s.block J)
    {d : ℕ} (count : FitSize J.card d) {z : V} (sharp : Sharp r.F z)
    (l : rk (Cub.reads r.F J z) ≤ 1) (x : V) : rk (incident r J x) ≤ d := by
  by_cases h : ∀ i ∈ J, rk (axisMap r.F i) ≤ 1
  · obtain ⟨v,nv,k⟩ := low_axis sharp l h
    exact row_case a live off count nv k x
  push Not at h
  obtain ⟨i,hi,h⟩ := h
  refine whole_case a live off count ?_ x
  have q : rk (whole r.F J) ≤ rk (r.F.right i) := by
    apply rk_mono
    intro M m
    funext j
    obtain ⟨c,t⟩ := high_axis sharp l hi h _ j.property
    change r.F.right j M = 0
    rw [t,LinearMap.smul_apply,m,smul_zero]
  exact q.trans ((LinearMap.range _).finrank_le.trans (by
    rw [finrank_self]; rcases count with u|u <;> omega))

theorem nine_case (a : Trial r s) (live : Disjoint r.I J) (off : Disjoint s.block J)
    (count : J.card = 9) {z : V} (sharp : Sharp r.F z)
    (o : Outside (Minor.walls r.F) r.y) (free : FreeRow r.y b)
    (m : z ∈ domain r.y b) {U : Submodule ℂ (Words 40)} (du : finrank ℂ U ≤ 2)
    (sub : ∀ w ∈ domain r.y b, LinearMap.range (Cub.reads r.F J w) ≤ U) :
    rk (incident r J b) ≤ 3 := by
  have t : FitSize J.card 3 := Or.inr ⟨count,rfl⟩
  have k := sub z m
  rcases ((Submodule.finrank_mono k).trans du).eq_or_lt with e|e
  · let A := Cub.reads r.F J
    by_cases wide : Minor.Wide A
    · have d := domain_dim (r := r) r.g.toFrame.right_ne free
      have v := broad (sharp J) e wide (o J) d inf_le_left
        (fun w h => (sub w h).trans (Submodule.eq_of_le_of_finrank_le k (du.trans e.ge)).ge)
      have u := uniform_price r.correct e v
      omega
    unfold Minor.Wide at wide
    push Not at wide
    obtain ⟨W,h,d⟩ := wide
    have y : LinearMap.range (whole r.F J) ≤ W.map (unpack J) := by
      rintro _ ⟨M,rfl⟩
      rw [sum_columns M,map_sum]
      apply Submodule.sum_mem
      intro i _
      exact ⟨_,h _ ⟨_,rfl⟩,unpack_at _ _⟩
    exact whole_case a live off t ((Submodule.finrank_mono y).trans
      ((Submodule.finrank_map_le _ _).trans (Nat.le_of_lt_succ d))) b
  exact narrow_case a live off t sharp (Nat.le_of_lt_succ e) b

end Rank41.Extra

#print axioms Rank41.Extra.narrow_case
#print axioms Rank41.Extra.nine_case

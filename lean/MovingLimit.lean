import SlotRows

/-! # The moving-plane bound through simultaneous dimension thirteen -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


theorem no_ordinary (g : r.Covered) (small : finrank ℂ r.simult ≤ 14)
    (eq : r.layer = r.realWords) {b : V} (p : r.Moving b)
    (d : 2 ≤ finrank ℂ (r.onPlane b)) : r.ordinary b = ⊥ := by
  apply eq_bot_iff.mpr
  intro B h
  rw [Submodule.mem_bot]
  by_contra nb
  apply r.no_physical g small p d h.1 nb
  apply LinearMap.ext
  intro a
  have e := r.ordinary_shot g h (a,0,0)
  rw [eq] at e
  have m := (Submodule.Quotient.mk_eq_zero _).mpr e
  change r.realWords.mkQ (r.shot b B (a,0,0)) = 0 at m
  rw [r.shot_family] at m
  exact m

theorem layer_low (g : r.Covered) : 12 ≤ finrank ℂ r.layer :=
  r.dim_real ▸ Submodule.finrank_mono (r.base_sub g)

theorem layer_strict (g : r.Covered) (small : finrank ℂ r.simult ≤ 14)
    (large : finrank ℂ r.E + 2 ≤ finrank ℂ r.pairSpace)
    (size : finrank ℂ r.E + finrank ℂ r.simult ≤ finrank ℂ r.pairSpace + 11) :
    finrank ℂ r.layer + 2 ≤ finrank ℂ r.simult := by
  have a := Submodule.finrank_mono r.layer_sub
  have l := r.layer_low g
  by_contra! lt
  have one : finrank ℂ r.simult ≤ finrank ℂ r.layer + 1 := by omega
  have s : r.layer ≠ r.simult := by
    intro e
    obtain ⟨b,_,p,mob⟩ := r.normal_fluid g general_all
    have u : r.onPlane b ≤ r.ordinary b := by
      intro B h
      apply (r.ordinary_iff g).mpr
      refine ⟨h,fun t => ?_⟩
      rw [e]
      exact r.shot_simult g h ⟨t,rfl⟩
    have t := Submodule.finrank_mono u
    have j := r.dim_onPlane b
    have q := r.ordinary_limit g (by omega) p mob (by omega)
    omega

  obtain ⟨P,hP,fail⟩ := r.outside_layer s
  have contradiction (b : V) (hp : P b) (ne : finrank ℂ (r.ordinary b) + finrank ℂ r.simult <
      finrank ℂ (r.onPlane b) + finrank ℂ r.layer) : False := by
    obtain ⟨w,hw,u,hu⟩ := fail b hp
    exact hu (r.deviate_zero.mpr (r.local_normal g one ne hw _))
  by_cases low : finrank ℂ r.layer ≤ 12
  · have eq := Submodule.eq_of_le_of_finrank_le (r.base_sub g) (low.trans r.dim_real.ge)
    obtain ⟨b,hb,p⟩ := r.moving_choice hP
    have j := r.dim_onPlane b
    have q := r.no_ordinary g small eq.symm p (by omega)
    apply contradiction b hb
    rw [q,finrank_bot]
    omega
  obtain ⟨b,hb,p,mob⟩ := r.normal_fluid g hP
  have j := r.dim_onPlane b
  have v := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne r.layer_sub s)
  have q := r.ordinary_limit g (by omega) p mob
  exact contradiction b hb (by omega)

theorem moving_limit (g : r.Covered) (small : finrank ℂ r.simult ≤ 13) :
    finrank ℂ r.pairSpace ≤ finrank ℂ r.E + 1 := by
  by_contra! d
  have a := r.layer_strict g (by omega) (by omega) (by omega)
  have c := r.layer_low g
  omega

theorem fourteen_inj (g : r.Covered) (small : finrank ℂ r.simult ≤ 14)
    (large : finrank ℂ r.E + 3 ≤ finrank ℂ r.pairSpace) : r.layer = r.realWords := by
  have a := r.layer_strict g small (by omega) (by omega)
  exact (Submodule.eq_of_le_of_finrank_le (r.base_sub g) (by rw [r.dim_real]; omega)).symm

end Rank41.Radial

#print axioms Rank41.Radial.moving_limit
#print axioms Rank41.Radial.fourteen_inj

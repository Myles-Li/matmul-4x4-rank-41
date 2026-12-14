import ExtraWeightTwo

/-! # A degree-two column can be removed -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

abbrev price (p : Poles.Pair) := wt p.val.1 + wt p.val.2

structure Omit (s : Split r) (b : V) where
  index : Poles.Pair
  cost : price index = 2
  probe : Extn.Quad →ₗ[ℂ] ℂ
  kills : ∀ p, p ≠ index → probe (term p) = 0
  check : ∀ Z ∈ outsideQuads s b, probe Z = 0 → Z = 0

theorem low_slot (i : Fin 6) (h : 4 ≤ i.val) : head (slot i) = 0 := by
  funext j
  change (if i.val = j.val then (1 : ℂ) else 0) = 0
  rw [if_neg (by omega)]

theorem low_term (p : Poles.Pair) (h : price p ≠ 2) (l : V →ₗ[ℂ] ℂ) :
    head (term p (l.comp head)) = 0 := by
  have t : 4 ≤ p.val.2.val := by
    have a := p.property
    unfold price wt at h
    split_ifs at h <;> omega
  rw [term,blend_apply,map_add,map_smul,map_smul,LinearMap.comp_apply,LinearMap.comp_apply,
    low_slot _ t,map_zero,zero_smul,smul_zero,add_zero]

theorem Arc.omit_one (f : Arc s) (a : Regular r s f.b) (g : Turn.Guide r.F (Turn.key s) r.y f.b)
    (d : finrank ℂ (outsideQuads s f.b) = 1) : Nonempty (Omit s f.b) := by
  obtain ⟨Z,h,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show outsideQuads s f.b ≠ ⊥ by intro e; rw [e,finrank_bot] at d; contradiction)
  obtain ⟨u,eu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := term)).mp h.1
  have some : ∃ i, price i = 2 ∧ u i ≠ 0 := by
    by_contra! z
    apply n
    apply Turn.weight_two f.inf.nrm a.four g d f.trial.two h
    intro l
    rw [← eu,LinearMap.sum_apply,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [LinearMap.smul_apply,map_smul]
    by_cases c : price i = 2
    · rw [z i c,zero_smul]
    rw [low_term i c,smul_zero]
  obtain ⟨i,e,t⟩ := some
  obtain ⟨p,q⟩ := coordinates independent_terms
  have rZ : p i Z = u i := by
    rw [← eu,map_sum]
    simp [q]
  refine ⟨⟨i,e,p i,fun j k => by rw [q,if_neg k.symm],?_⟩⟩
  intro W m w
  have l : Extn.line Z = outsideQuads s f.b := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr h) (d.le.trans (finrank_span_singleton n).ge)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (l.ge m)
  rw [map_smul,rZ,smul_eq_mul] at w
  rw [(mul_eq_zero.mp w).resolve_right t,zero_smul]

end Rank41.Extra

#print axioms Rank41.Extra.Arc.omit_one

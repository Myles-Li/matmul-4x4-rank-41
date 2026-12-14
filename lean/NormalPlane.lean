import NoPhysical
import BlindColumns

/-! # Normals in general position with respect to all label supports -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


abbrev allBlind (s : Set (Fin n)) := blind r.F r.y s

def Normal (b : V) :=
  (∃ z, r.y ⬝ᵥ z = 0 ∧ b ⬝ᵥ z ≠ 0) ∧
    ∀ s, r.allBlind s ≠ ⊥ → ∃ z ∈ r.allBlind s, b ⬝ᵥ z.val ≠ 0

theorem normal_choice {P : V → Prop} (g : General P) :
    ∃ b, P b ∧ r.Normal b ∧ r.Mobile b := by
  classical
  let κ := {s : Set (Fin n) // r.allBlind s ≠ ⊥}
  have ne : (⊤ : Submodule ℂ (perp r.y)) ≠ ⊥ := by
    intro e
    have d := congrArg (fun H : Submodule ℂ (perp r.y) => finrank ℂ H) e
    rw [finrank_top,perp_dim r.g.toFrame.right_ne,finrank_bot] at d
    contradiction
  let L : Option κ → Submodule ℂ (perp r.y)
    | none => ⊤
    | some s => r.allBlind s.val
  have h (i) : L i ≠ ⊥ := by
    cases i with
    | none => exact ne
    | some s => exact s.property
  choose z hz nz using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (h i)
  let Q := fun i => perp (z i).val
  have a (i) : Q i ≠ ⊤ := by
    have f := perp_dim (show (z i).val ≠ 0 from fun e => nz i (Subtype.ext e))
    intro e
    change finrank ℂ (Q i) = 3 at f
    rw [e,finrank_top,dimV] at f
    contradiction
  obtain ⟨b,⟨hb,m⟩,p⟩ := r.choose_mobile (g.avoid Q a)
  have t (i) : b ⬝ᵥ (z i).val ≠ 0 := by rw [dotProduct_comm]; exact m i
  refine ⟨b,hb,⟨⟨_,(z none).property,t none⟩,?_⟩,p⟩
  intro s hs
  exact ⟨_,hz (some ⟨s,hs⟩),t (some ⟨s,hs⟩)⟩


theorem blind_column {B : Mat4} (yb : vecMul r.y B = 0) (v : V) :
    (⟨B *ᵥ v, hitsY yb v⟩ : perp r.y) ∈ r.allBlind (dark r.F B) := by
  intro M hm
  have a : send r.F M B = 0 := by
    funext i
    by_cases e : r.F.right i B = 0
    · simp [e]
    · simp [hm i e]
  have eq := recover _ r.correct M B
  rw [a,map_zero] at eq
  change M *ᵥ B *ᵥ v = 0
  rw [mulVec_mulVec,← eq,zero_mulVec]

theorem faithful {b : V} (p : r.Normal b) {B : Mat4} (yb : vecMul r.y B = 0)
    (nb : B ≠ 0) {t : T} (e : send r.F (r.panel b t) B = 0) : t = 0 := by
  have no : r.allBlind (dark r.F B) ≠ ⊥ := by
    intro he
    apply nb
    apply Matrix.mulVec_injective
    funext v
    have h := r.blind_column yb v
    rw [he,Submodule.mem_bot] at h
    rw [zero_mulVec]
    exact congrArg Subtype.val h
  obtain ⟨z,hz,bz⟩ := p.2 _ no
  have sense (v : perp r.y) :
      restrictY r.y (r.panel b t) v = (b ⬝ᵥ v.val) • t.1 := by
    change r.panel b t *ᵥ v.val = _
    rw [panel_apply,surface_apply,adjust_eq,add_mulVec,add_mulVec,sub_mulVec,sub_mulVec,
      smul_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,outer_apply,outer_apply,
      outer_apply,outer_apply,outer_apply,show r.y ⬝ᵥ v.val = 0 from v.property]
    simp
  have kill : restrictY r.y (r.panel b t) z = 0 := by
    apply hz
    intro i hi
    exact (mul_eq_zero.mp (congrFun e i)).resolve_right hi
  rw [sense] at kill
  have ht := (smul_eq_zero.mp kill).resolve_left bz
  have zero : restrictY r.y (r.panel b t) = 0 := by
    apply LinearMap.ext
    intro v
    rw [sense,ht,smul_zero,LinearMap.zero_apply]
  have h : (⟨r.panel b t,e⟩ : unseen r.F B) = 0 := by
    apply unseen_injective r.correct r.yv r.g.detects nb
    rw [map_zero]
    exact zero
  apply r.panel_inj p.1
  rw [map_zero]
  exact congrArg Subtype.val h

theorem moving_choice {P : V → Prop} (g : General P) :
    ∃ b, P b ∧ r.Moving b := by
  obtain ⟨b,w,p,m⟩ := r.normal_choice g
  refine ⟨b,w,p.1,m,?_⟩
  intro B _ nb
  apply (injective_iff_map_eq_zero _).mpr
  intro t e
  exact r.faithful p (r.pair_le B.property) (fun h => nb (Subtype.ext h)) e

end Rank41.Radial

#print axioms Rank41.Radial.normal_choice
#print axioms Rank41.Radial.faithful
#print axioms Rank41.Radial.moving_choice

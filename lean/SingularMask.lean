import VariationBound

/-! # The exceptional support of a singular transfer -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


variable {b c : V} {B W : r.pairSpace} {z : perp r.y}

def darkLive (B : Mat4) := {i | r.F.right i B = 0 ∧ i ∉ r.I}

def visible (z : perp r.y) := ∀ s, z ∈ r.allBlind s → r.allBlind s = ⊤

def preserve (b c : V) := ∀ s, (∀ z ∈ r.allBlind s, b ⬝ᵥ z.val = 0) →
    ∀ z ∈ r.allBlind s, c ⬝ᵥ z.val = 0

def shots (b : V) : r.pairSpace →ₗ[ℂ] T →ₗ[ℂ] Words n where
  toFun := r.shot b
  map_add' x y := LinearMap.ext fun u => (send r.F (r.panel b u)).map_add x.val y.val
  map_smul' t x := LinearMap.ext fun u => (send r.F (r.panel b u)).map_smul t x.val

theorem panel_at (b : V) (t : T) (w : perp r.y) :
    r.panel b t *ᵥ w.val = (b ⬝ᵥ w.val) • t.1 := by
  rw [panel_apply,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,surface_at,outer_apply,
    outer_apply,show r.y ⬝ᵥ w.val = 0 from w.property]
  simp

theorem radial_inj (nb : FreeRow r.y b) (nw : W ≠ 0) : RadialInj (r.shot b W) := by
  intro t a e
  have zero : restrictY r.y (r.panel b t) = 0 := by
    apply LinearMap.ext
    intro v
    change r.panel b t *ᵥ v.val = 0
    rw [panel_at,a,smul_zero]
  have h : (⟨r.panel b t,e⟩ : unseen r.F W.val) = 0 := by
    apply unseen_injective r.correct r.yv r.g.detects (fun u => nw (Subtype.ext u))
    rw [map_zero]
    exact zero
  apply r.panel_inj nb
  rw [map_zero]
  exact congrArg Subtype.val h

theorem bad_mask (g : r.Covered) (nb : FreeRow r.y b) (nw : W ≠ 0)
    (bad : ¬ Function.Injective (r.shot b W)) :
    ∀ w ∈ r.allBlind (r.darkLive W.val), b ⬝ᵥ w.val = 0 := by
  rw [injective_iff_map_eq_zero] at bad
  push Not at bad
  obtain ⟨t,e,nt⟩ := bad
  have a : t.1 ≠ 0 := fun h => nt (r.radial_inj nb nw _ h e)
  intro w hw
  have z : r.panel b t *ᵥ w.val = 0 := by
    apply hw
    intro i hi
    by_cases h : i ∈ r.I
    · exact r.panel_off g b t i (r.silent i h)
    exact (mul_eq_zero.mp (congrFun e i)).resolve_right (fun k => hi ⟨k,h⟩)
  rw [panel_at] at z
  exact (smul_eq_zero.mp z).resolve_right a

theorem live_column {H : Mat4} (yb : vecMul r.y H = 0) (v : V)
    (a : ∀ i ∈ r.darkLive W.val, r.F.right i H = 0) :
    (⟨H *ᵥ v,hitsY yb v⟩ : perp r.y) ∈ r.allBlind (r.darkLive W.val) := by
  intro M hm
  apply r.blind_column yb v M
  exact fun i hi => hm i (fun m => hi (a _ m))

theorem bad_line (g : r.Covered) (nb : FreeRow r.y b) (pr : r.preserve b c)
    (hw : r.family b W = 0) (bad : ¬ Function.Injective (r.shot b W)) :
    LinearMap.range (r.shot b W) ≤ r.lineWords b c := by
  by_cases nw : W = 0
  · change LinearMap.range (r.shots b W) ≤ _
    rw [nw,map_zero,LinearMap.range_zero]
    exact bot_le
  rintro _ ⟨t,rfl⟩
  refine ⟨r.physical_thin g hw ⟨t,rfl⟩,?_⟩
  let H := r.physical b W t
  have a (i) (m : i ∈ r.darkLive W.val) : r.F.right i H = 0 := by
    have x := congrFun (physical_at hw t).2 i
    rw [send_apply,shot_apply,send_apply,m.1,mul_zero] at x
    exact (mul_eq_zero.mp x).resolve_left (fun e => m.2 ((mem_zeros _ _).mpr e))
  change vecMul c H = 0
  apply dot_tests
  intro v
  rw [dotProduct_comm,← dotProduct_mulVec]
  exact pr _ (r.bad_mask g nb nw bad) _ (r.live_column (physical_at hw t).1 v a)

end Rank41.Radial

#print axioms Rank41.Radial.bad_line

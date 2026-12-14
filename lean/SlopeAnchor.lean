import SlopeLoss

/-! # The exceptional planes come from low-rank members of the pencil -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


open CoefficientRankSum RectangularCompletion

def cuts (r : Radial 40) (D : Submodule ℂ V) := vanishOn D ⊓ firstSlot r

theorem low_source {A N : LabelRead} (p : Nice A N) (q : Same A N r.A r.N)
    {D : Submodule ℂ V} (h : Plane.Two D) (e : 6 < finrank ℂ (cuts r D)) :
    ∃ c : ℂ, (entries N - c • entries A).rank ≤ 2 ∧
      D = ann (LinearMap.ker (entries N - c • entries A).mulVecLin) := by
  have k : cuts r D = vanishOn D ⊓ LinearMap.ker (A.prod N) := by
    ext M
    change (M ∈ vanishOn D ∧ M ∈ firstSlot r) ↔ M ∈ vanishOn D ∧ A.prod N M = 0
    rw [first_iff,← q M]
    exact and_congr_right fun _ => ⟨fun a => Prod.ext a.1 a.2,fun a => Prod.mk.inj a⟩
  have a := Twv.balance (vanishOn D) (A.prod N)
  rw [← k] at a
  have z := vanishing_size h
  have l : finrank ℂ (ann D) = 2 := by
    have u := ann_dim D
    rw [show finrank ℂ D = 2 from h] at u
    omega
  have m : ¬ ∀ M ∈ vanishOn D, A M = 0 := by
    intro b
    have j := Submodule.finrank_mono (read_vanish b)
    have i := ker_dim (entries A)
    exact (show ∀ a b c : ℕ, a=2 → a≤b → c+b=4 → 3≤c → False by
      intros;omega) _ _ _ l j i p.high
  obtain ⟨c,v⟩ := two_readings (vanishOn D) A N (by omega) m
  have b := read_vanish v
  rw [map_sub,map_smul] at b
  have u := Submodule.finrank_mono b
  have w := ker_dim (entries N - c • entries A)
  have f := p.diff c
  have y := (show ∀ a b c : ℕ, a=2 → a≤b → c+b=4 → 2≤c → c≤2 ∧ b≤a by
    intros;omega) _ _ _ l u w f
  exact ⟨c,y.1,by rw [← Submodule.eq_of_le_of_finrank_le b y.2,ann_ann]⟩

end Rank41.Ten

#print axioms Rank41.Ten.low_source

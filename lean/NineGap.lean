import NineWindow

/-! # The reflected quotient has at least three unused dimensions -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


variable (m : r.Mirror s) (t : Twv.Frame r)

def tokenMap (m : r.Mirror s) : window t s →ₗ[ℂ] Module.Dual ℂ s.Q where
  toFun u := s.both.liftQ _ (token_zero m t u)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩ := s.both.mkQ_surjective x
    change token t s (a+b) ⬝ᵥ w.val = token t s a ⬝ᵥ w.val + token t s b ⬝ᵥ w.val
    rw [map_add,add_dotProduct]
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩ := s.both.mkQ_surjective x
    change token t s (c • a) ⬝ᵥ w.val = c • (token t s a ⬝ᵥ w.val)
    rw [map_smul,smul_dotProduct]

include m

theorem token_inj : Function.Injective (tokenMap t m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u z
  apply Subtype.ext
  exact visible m t (fun w h => LinearMap.congr_fun z (s.both.mkQ ⟨w,h⟩))

theorem reflected_gap (k : finrank ℂ (LinearMap.ker t.res) = 3) :
    finrank ℂ (LinearMap.range (s.shared r.p)) + 3 ≤ finrank ℂ s.Q := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := s.Q)
  have l : LinearMap.range (tokenMap t m) ≤ (LinearMap.range (s.shared r.p)).dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro y ⟨C,rfl⟩
    exact quiet_zero m t x C
  have f := Submodule.finrank_mono l
  rw [LinearMap.finrank_range_of_inj (token_inj m t)] at f
  exact (Nat.add_le_add_left ((window_dim t k s).trans f) _).trans_eq
    (Subspace.finrank_add_finrank_dualAnnihilator_eq _)

theorem five (k : finrank ℂ (LinearMap.ker t.res) = 3) :
    5 ≤ finrank ℂ s.pairSpace := by
  have j := reflected_gap m t k
  have e := s.quotient_dim
  have a := s.size
  omega

end Rank41.Nine

#print axioms Rank41.Nine.token_inj
#print axioms Rank41.Nine.reflected_gap
#print axioms Rank41.Nine.five

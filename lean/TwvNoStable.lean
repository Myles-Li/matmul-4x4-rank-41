import TwvStableBound
import TwvPlainReadback

/-! # Exclusion of the stable system -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}

namespace Frame
variable (t : Frame r)

local instance (t : Frame r) : AddCommGroup t.blank :=
  Module.addCommMonoidToAddCommGroup ℂ

private theorem tests_finite {X : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] : Module.Finite ℂ (Coordinates.Tuples X →ₗ[ℂ] ℂ) := by
  unfold Coordinates.Tuples
  infer_instance

set_option synthInstance.maxHeartbeats 150000 in
theorem no_stable (g : r.Strong) (two : r.I.card = 2) (no : ¬r.HasPair)
    (wide : Wide r.F r.y) (b : r.BroadColumns) (h : NoColumn r)
    (d : finrank ℂ r.pairSpace ≤ 4) (cl : t.Closed)
    (l : 3 ≤ finrank ℂ (LinearMap.ker t.res)) (s : t.Stable) : False := by
  let : AddCommGroup t.nullRows := Module.addCommMonoidToAddCommGroup ℂ
  have k := t.stable_three g two d l s
  have z := t.stable_iff.mp s
  obtain ⟨u,v⟩ := t.stable_null two z
  have m : finrank ℂ t.nullRows = 3 := by rw [u,k]
  have da : finrank ℂ t.Coords = 3 := by
    change finrank ℂ (t.nullRows →ₗ[ℂ] ℂ) = 3
    rw [finrank_linearMap,finrank_self,mul_one,m]
  have db : finrank ℂ t.blank = 6 := by
    rw [v,t.dim_pool two wide cl,t.dim_slice two wide,← t.dim_piece,z,finrank_bot,k]
  have : FiniteDimensional ℂ t.blank := Module.finite_of_finrank_eq_succ db
  have : Module.Finite ℂ (Coordinates.Tuples t.blank →ₗ[ℂ] ℂ) := tests_finite
  have ex := Coordinates.expansion t.readColumn da db (t.columns_regular h m) b
  obtain ⟨w,hw⟩ := t.representation
  exact expansion_conflict g.cov two ex t.projectionRows da.le
    (t.visible_size two s ((by decide : 0 < 3).trans_le l) no)
    (t.packing w) (t.packed_plain hw)

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.no_stable

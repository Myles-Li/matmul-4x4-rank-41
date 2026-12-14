import HorizontalLift

/-! # At most five physical dimensions on the exceptional projection -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

open Horizontal
namespace Drop
variable {v b : V} (g : Drop d v)
include g


theorem lower (m : Model d) : 9 ≤ finrank ℂ m.firstImage := by
  let W := sectionAt m.firstImage (perp v)
  obtain ⟨b,k,p⟩ := Horizontal.choose d g.nz W
  apply le_trans _ (Submodule.finrank_mono (show W ≤ m.firstImage from inf_le_left))
  apply k.large g.nz inf_le_right p (g.pair b)
  intro T h M a l
  obtain ⟨u,z,_⟩ := here_iff.mp h
  refine ⟨g.lift m u z M a l,fun x => ?_⟩
  change v ⬝ᵥ (blocks r.F M T *ᵥ x) = 0
  rw [dotProduct_mulVec,blocks_row,z,← readAt_eq,map_zero,zero_dotProduct]

omit g in
def residualSpace (m : Model d) :=
  (m.physical ⊓ LinearMap.ker (LinearMap.fst ℂ Mat4 Mat4)).map (LinearMap.snd ℂ Mat4 Mat4)

theorem upper (m : Model d) : finrank ℂ (residualSpace m) ≤ 5 := by
  have a := g.lower m
  have h := Twv.balance m.physical (LinearMap.fst ℂ Mat4 Mat4)
  have z := m.ceiling
  unfold Model.firstImage at a
  exact (Submodule.finrank_map_le _ _).trans (by omega)

omit g in
theorem contains (m : Model d) {Z : Tensor 40} (a : Z ∈ cut t d.j) :
    Realizes r (residualSpace m) Z := by
  intro M k l
  refine ⟨_,⟨m.contains (d.vertical a) k (fun _ => rfl) l,?_⟩,rfl⟩
  change blocks r.F M 0 = 0
  ext i j
  exact congrFun (map_zero (readAt r.F M)) j

end Drop
end Rank41.Ten

#print axioms Rank41.Ten.Drop.lower
#print axioms Rank41.Ten.Drop.upper
#print axioms Rank41.Ten.Drop.contains

import ExtraEliminate
import MinorPhysical

/-! # Exclusion of all five profiles in dimension thirteen -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r v : Radial 40}

theorem no_thirteen (a : r.FinalChart v)
    (d : finrank ℂ r.simult = 13) (more : finrank ℂ r.E < finrank ℂ r.pairSpace)
    (h : 2 ≤ finrank ℂ r.H) (o : Outside (Minor.walls r.F) r.y)
    (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (u : rankChoice r.F r.y) (g : simultaneous r.F r.y) (k : Turn.Choice r.F r.y) :
    False := by
  have b : ∃ b, FreeAt r b := Minor.faithful a d.le more o
  obtain ⟨s,c⟩ := Extra.normalize a.front.cov d more b
  have t : Trial r s := ⟨a.front,a.no,c,more,b,a.chosen.two,a.slots.1,
    s.circuit a.front a.broad a.no c more b u⟩
  exact t.impossible o fp a.walls fp fq a.broad g k a.chosen.eligible h

end Rank41.Extra

#print axioms Rank41.Extra.no_thirteen

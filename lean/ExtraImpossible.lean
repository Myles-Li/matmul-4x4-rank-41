import ExtraGround

/-! # A first matrix that kills the moving column has too few invisible inputs -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem one_impossible (p : Outside (flatWall r.F) r.y) (q : Outside (fillWall r.F) r.y)
    {z : V} (y : Outside (ground r.F) z) {M : Mat4} (nz : M ≠ 0) (k : M *ᵥ z = 0)
    (t : 4 ≤ finrank ℂ (freeInputs r.F (lit r.F M) ⊓ RowsOff r.y : Submodule ℂ Mat4)) :
    False := by
  let J := lit r.F M
  let K := LinearMap.ker M.mulVecLin
  have a : K ≠ ⊤ := by
    intro e
    apply nz
    apply applyMat_inj
    rw [map_zero]
    exact LinearMap.ext fun u => (show u ∈ K from e.ge Submodule.mem_top)
  have sub : ground r.F J ≤ K := (Restriction.off_iff _ _).mp
    (kill_ground r.F J r.correct (fun i hi => not_ne_iff.mp (mt (lit_iff i).mpr hi)))
  have n : z ∉ ground r.F J := fun h => a (top_unique ((y J h).ge.trans sub))
  have l := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne sub
    (fun e => n (e.ge (show z ∈ K from k))))
  have m := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr a)
  rw [finrank_top,dimV] at m
  have v : finrank ℂ (ground r.F J) ≤ 2 := by omega
  obtain ⟨d,e⟩ := four_fill p q v t
  have w : M.rank + finrank ℂ K = 4 := ker_dim M
  exact no_one r.correct (rank_one_of_nonzero (by omega) nz) d e

end Rank41.Extra

#print axioms Rank41.Extra.one_impossible

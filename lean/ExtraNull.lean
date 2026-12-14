import ExtraVariation

/-! # The same contraction when the additional response vanishes identically -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


namespace Split
variable (s : Split r) {c : V} {C : r.pairSpace} {Q : Quad}

theorem silent (g : r.Covered) (m : B ∈ r.onPlane b)
    (quiet : s.K = 0) (k : ∀ x, variation r b c B C x ∈ r.simult)
    (q : Extn.Sym Q) (fit : Extn.Fits r b C Q) (i : Fin 4) :
    vecMul c (s.H b B (Q (coord i))) = 0 := by
  let R := (atRow b).comp (s.body.comp (variation r b c B C))
  let H := (atRow c).comp (s.H b B)
  have e (x y : T) : vecMulVec y.1 (R x) =
      heat r b C x y + vecMulVec x.1 (H y) := by
    have e := energy_variation r b c B C x y
    rw [energy_apply,field_apply,r.read_panel (k _),s.act g (k _),
      s.act g (r.shot_simult g m ⟨y,rfl⟩),quiet] at e
    simp only [LinearMap.zero_apply,smul_zero,add_zero] at e
    exact e
  have t : Extn.Balanced 0 (R+H) 0 := by
    intro x y
    simp only [LinearMap.add_apply,LinearMap.zero_apply,zero_smul,add_zero,vecMulVec_add]
    rw [e,e,heat_swap r b C y x]
    abel
  have z (x) : R x = - H x := eq_neg_of_add_eq_zero_left (t.kernel (x := x) rfl)
  have ctr := contract_congr (Q := Q) e
  rw [contract_add,heat_contract r b C fit,zero_add] at ctr
  change H (Q (coord i)) = 0
  funext j
  have a := congrArg (fun M : Mat4 => M i j) ctr
  rw [contract_rows' q,contract_rows,z,Pi.neg_apply] at a
  change H (Q (coord i)) j = 0
  linear_combination -a / 2

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.silent

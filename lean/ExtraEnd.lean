import ExtraJump

/-! # Removing a quadratic supported on the radial plane, including special values -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
variable {Q : Extn.Quad}

theorem end_row (nB : B ≠ 0) (q : Extn.Sym Q)
    (h : sumQuad (sample r b) Q = 0) (z : ∀ i, Q (coord i) = 0) : Q = 0 := by
  let a := side (Q side)
  let d := 2 * side (Q cross)
  let e := cross (Q cross)
  have eq : a • ((read r r.X * read r r.X) * word r B) +
      d • ((read r r.X * read r r.P) * word r B) +
      e • ((read r r.P * read r r.P) * word r B) = 0 := by
    funext i
    have m := (tail_expansion q z (sample r b i)).symm.trans (congrFun h i)
    have y : sample r b i (Extn.radial 1 0) = read r r.X i := by
      change read r (r.panel b _) i = _
      rw [panel_unit]
    have x : sample r b i (Extn.radial 0 1) = read r r.P i := by
      change read r (r.panel b _) i = _
      simp [Extn.radial,panel_apply]
    rw [x,y,Pi.zero_apply] at m
    simp only [a,d,e,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul,Pi.zero_apply]
    linear_combination word r B i * m
  obtain ⟨za,zd,ze⟩ := radial_independent nB eq
  have zc : side (Q cross) = 0 := (mul_eq_zero.mp zd).resolve_left two_ne_zero
  have u : Q side = 0 := by rw [tail_sym q z side,q cross side,zc,show side (Q side) = 0 from za]; rfl
  have k : Q cross = 0 := by rw [tail_sym q z cross,zc,show cross (Q cross) = 0 from ze]; rfl
  apply LinearMap.ext
  intro l
  rw [tail_sym q z l,q side l,q cross l,u,k,map_zero]
  rfl

theorem Split.end_zero (s : Split r) (g : r.Covered) (m : B ∈ r.onPlane b)
    (nB : B ≠ 0) (inj : Function.Injective (r.shot b B))
    (q : Extn.Sym Q) (h : sumQuad (sample r b) Q = 0)
    (v : ∀ i, s.H b B (Q (coord i)) = 0)
    (t : s.coefficient b B (Q (s.coefficient b B)) = 0) : Q = 0 := by
  let l := s.coefficient b B
  have z (x : T) (e : s.H b B x = 0) (k : l x = 0) : x = 0 := by
    apply inj
    rw [map_zero,← s.H_eq g m,e,show s.coefficient b B x = 0 from k,map_zero,zero_smul,add_zero]
  have u : Q l = 0 := by
    refine z (Q l) ?_ t
    rw [← head_expansion l (s.radial_zero),map_sum,map_sum]
    exact Finset.sum_eq_zero (fun i _ => by rw [map_smul,map_smul,v,smul_zero])
  exact end_row nB q h (fun i => z _ (v i) (by rw [q,u,map_zero]))

end Rank41.Extra

#print axioms Rank41.Extra.Split.end_zero

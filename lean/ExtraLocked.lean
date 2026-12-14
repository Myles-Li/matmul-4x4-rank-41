import ExtraGoodFourth
import PairScreens

/-! # Two-dimensional paired images in a common three-space -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


def combined (B : r.pairSpace) : Submodule ℂ V :=
  LinearMap.range B.val.vecMulLinear ⊔ LinearMap.range (r.mate B).vecMulLinear

def doubleRead (B : r.pairSpace) := viewPair B.val.vecMulLinear (r.mate B).vecMulLinear

theorem combined_low (n : B ≠ 0) (h : ∀ c, rk (doubleRead B c) ≤ 1) :
    finrank ℂ (combined B) ≤ 1 := by
  by_contra! high
  have v : B.val ≠ 0 := fun e => n (Subtype.ext e)
  have nz : ∃ c, vecMul c B.val ≠ 0 := by
    by_contra! bad
    exact v (Matrix.vecMul_injective (funext fun x => (bad x).trans (vecMul_zero x).symm))
  obtain ⟨a,e⟩ := low_pair (f := B.val.vecMulLinear) (g := (r.mate B).vecMulLinear)
    (fun x => by rw [← viewPair_range]; exact h x) high nz
  have m : r.mate B = a • B.val := by
    apply Matrix.vecMul_injective
    funext x
    change vecMul x (r.mate B) = vecMul x (a • B.val)
    rw [vecMul_smul]
    exact e x
  apply no_scalar r.correct r.g.detects r.pure.independent B.val v a
  change send r.F r.P B.val = a • send r.F r.X B.val
  rw [← r.mate_eq,m,map_smul]

theorem grid_pair {x : r.E} (h : x ∈ LinearMap.range (r.pairedGrid B)) :
    x.val.1 ∈ combined B ∧ x.val.2 ∈ combined B := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨Submodule.mem_sup_left ⟨c,rfl⟩,Submodule.mem_sup_right ⟨c,rfl⟩⟩

theorem same_ray {U W : Submodule ℂ V} (low : finrank ℂ U ≤ 1) {x : V}
    (n : x ≠ 0) (a : x ∈ U) (b : x ∈ W) : U ≤ W :=
  (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr a)
    (low.trans (finrank_span_singleton n).ge)).ge.trans
    ((Submodule.span_singleton_le_iff_mem _ _).mpr b)

theorem locked (no : ¬r.HasPair) (d : finrank ℂ r.E ≤ 3) {C : r.pairSpace}
    (n : B ≠ 0) (k : C ≠ 0) (a : finrank ℂ (combined B) ≤ 1) :
    combined B ≤ combined C := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := r.E)
  let U := LinearMap.range (r.pairedGrid B)
  let W := LinearMap.range (r.pairedGrid C)
  have m : U ⊓ W ≠ ⊥ := by
    intro e
    have x := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [e,finrank_bot,add_zero] at x
    have y := (Submodule.finrank_le (U ⊔ W)).trans d
    have u : 2 ≤ finrank ℂ U := Twv.grid_rank no n
    have w : 2 ≤ finrank ℂ W := Twv.grid_rank no k
    omega
  obtain ⟨x,h,t⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m
  obtain ⟨v,z⟩ := grid_pair (B := B) h.1
  obtain ⟨v',z'⟩ := grid_pair (B := C) h.2
  by_cases u : x.val.1 = 0
  · exact same_ray a (fun l => t (Subtype.ext (Prod.ext u l))) z z'
  exact same_ray a u v v'

end Rank41.Extra

#print axioms Rank41.Extra.combined_low
#print axioms Rank41.Extra.locked

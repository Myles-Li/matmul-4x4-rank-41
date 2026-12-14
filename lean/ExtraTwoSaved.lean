import ExtraFirstPair

/-! # Saving the two remaining degrees with radial rows -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Arc
variable (f : Arc s)

theorem two_saved {η : V} (p : Highest (s.H f.b f.v) f.a) (m : FirstPeak r f.b f.a)
    (q : GoodRows s ends (fun _ => η) f.b) (v : Broad s f.b) :
    ∃ t k, (f.layout k t).det ≠ 0 ∧ ∑ i, f.weight (k i) + 2 ≤ 4 * f.d := by
  obtain ⟨t,a,c⟩ := ((f.first_pair (f.radial_best m q)).and (f.all_rows p v)).exists
  have b : f.Offers t 2 f.d := fun U j => c U (j.trans (by decide))
  obtain ⟨k,z,g⟩ := ((a.step b).step c).matrix
  exact ⟨t,k,z,by have := f.degree; omega⟩

theorem force_five (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (p : Highest (s.H f.b f.v) f.a) (a : Regular r s f.b)
    (g : Turn.Guide r.F (Turn.key s) r.y f.b) (e : Eligible (entries r.A) (entries r.N))
    {η : V} (m : FirstPeak r f.b f.a) (q : GoodRows s ends (fun _ => η) f.b)
    (v : Broad s f.b) : s.block.card = 5 := by
  obtain ⟨o⟩ := f.omit_one a g (f.only_one fp fq a e)
  obtain ⟨t,k,n,h⟩ := f.two_saved p m q v
  have b := f.cost_of_layout o n
  apply le_antisymm f.block_cap
  by_contra! bad
  have l : 13 ≤ finrank ℂ s.Result := by
    have w := s.result_dim f.trial.circuit
    omega
  have d := f.degree
  have u := Nat.mul_le_mul_right f.d l
  rcases f.sharp_bill fp fq a.peak e b with x|x <;> omega

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.force_five

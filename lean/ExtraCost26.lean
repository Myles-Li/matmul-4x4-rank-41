import ExtraMiddleRows

/-! # A projected kernel basis of total degree at most 26 plus four times the section degree -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Arc
variable (f : Arc s)

theorem choose_four (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (p : Highest (s.H f.b f.v) f.a) :
    ∃ t k, (f.layout k t).det ≠ 0 ∧ ∑ i, f.weight (k i) ≤ 4 * f.d := by
  obtain ⟨i,h,e⟩ := f.cheap_row
  obtain ⟨t,a,b,c⟩ := (e.and ((f.middle_rows p).and (f.fourth fp fq))).exists
  have w : f.Offers t 1 f.d := fun U j => b U (j.trans (by decide))
  obtain ⟨k,z,g⟩ := ((((start h a).step w).step b).step c).matrix
  exact ⟨t,k,z,g.trans (by have := f.degree; omega)⟩

theorem cost26 (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (p : Highest (s.H f.b f.v) f.a) (a : Regular r s f.b)
    (g : Turn.Guide r.F (Turn.key s) r.y f.b) (e : Eligible (entries r.A) (entries r.N)) :
    f.BasisCost (26 + 4 * f.d) := by
  obtain ⟨o⟩ := f.omit_one a g (f.only_one fp fq a e)
  obtain ⟨t,k,n,m⟩ := f.choose_four fp fq p
  obtain ⟨⟨ι,fi,x,y,d,card,q,z,i,l⟩⟩ := f.cost_of_layout o n
  exact ⟨⟨ι,fi,x,y,d,card,q,z,i,l.trans (Nat.add_le_add_left m _)⟩⟩

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.cost26

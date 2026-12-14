import ExtraCenterCost

/-! # The centered column contradicts the degree bound -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s) (f : Arc s)

theorem impossible_price (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (peak : Peak r f.b) (el : Eligible (entries r.A) (entries r.N)) (five : s.block.card = 5)
    {a : ℂ} {k : Fin 4 → T} {m : ℕ} (h : p.Chosen f a k m)
    (c : Discount f m) (g : f.BasisCost (26+(f.total k-f.d))) : False := by
  have dim : finrank ℂ s.Result = 12 := by
    have w := s.result_dim f.trial.circuit
    omega
  have y := f.price_total k
  have u := h.2.2
  have l := f.degree
  have v := c.1
  have t := f.sharp_bill fp fq peak el g
  rw [dim] at t
  have d : f.d = 3 := by omega
  rcases c.2 d with m2 | ⟨m3,empty⟩
  · omega
  have q := f.bill fp fq peak (m := 0) (by intro J j; rw [empty] at j; simp at j) g
  rw [dim,mul_zero] at q
  omega

theorem exclude (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (el : Eligible (entries r.A) (entries r.N)) (five : s.block.card = 5)
    (d : finrank ℂ s.remaining = 15) (ar : Regular r s f.b)
    (g : Turn.Guide r.F (Turn.key s) r.y f.b)
    (p0 : p.Optimal f.b f.a) (high : Highest (s.H f.b f.v) f.a)
    (v : Broad s f.b) (endsOk : f.d = 3 → SelectedRows s f.b f.v ends (fun _ => f.a)) : False := by
  obtain ⟨o⟩ := f.omit_one ar g (f.only_one fp fq ar el)
  have j := p.find_rows f fp fq el ar.peak p0 high v endsOk
  obtain ⟨a,⟨m,k,c,h⟩,i,l⟩ := (j.and ((f.general_kept o).and f.full_squares)).exists
  exact p.impossible_price f fp fq ar.peak el five h c
    (p.improved_cost f el d five o h i l (f.everywhere fp fq ar.peak el a))

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.exclude

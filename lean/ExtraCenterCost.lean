import ExtraCenterColumn

/-! # Independence of the centered column -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s) (f : Arc s)

open Minor

theorem improved_cost (e : Eligible (entries r.A) (entries r.N))
    (d : finrank ℂ s.remaining = 15) (five : s.block.card = 5) (o : Omit s f.b)
    {a : ℂ} {m : ℕ} {k : Fin 4 → T} (h : p.Chosen f a k m)
    (i : LinearIndependent ℂ (f.restrictedAt o a))
    (j : LinearIndependent ℂ (squares r (f.a+a • f.b)))
    (u : outsideQuads s (f.a+a • f.b) ≠ ⊥) :
    f.BasisCost (26+(f.total k-f.d)) := by
  obtain ⟨L,v,l,n⟩ := p.outside_square f.trial e d five (f.finite a) j u
  obtain ⟨w,x,g,y,z⟩ := p.new_column f e h v l
  apply f.extend_twenty o g z i
  have sub : Submodule.span ℂ (Set.range (f.restrictedAt o a)) ≤
      panelSpace.map (screen r (f.a+a • f.b) s.restᶜ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact square_in s _ t.val
  intro bad
  apply n
  apply (Submodule.smul_mem_iff _ (f.table_det h.1)).mp
  exact ⟨_,sub bad,y⟩

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.improved_cost

import TenProducts

/-! # The two remaining quadratic equations -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


structure Table (d : Chart t) where
  a : binary 1
  b : binary 1
  q : binary 2
  p : binary 2
  lines : PairBasis d.lines a b
  lift : ∀ w ∈ d.quadrics, ∃ v : binary 1, ∃ c k : ℂ, w = products a b v + (c • q + k • p)

theorem Chart.table (d : Chart t) : Nonempty (Table d) := by
  obtain ⟨a,b,l⟩ := two_generators d.dim_lines
  let A := LinearMap.range (products a b)
  obtain ⟨C,u⟩ := Submodule.exists_isCompl A
  let B := C ⊓ d.quadrics
  have k : Disjoint A B := u.disjoint.mono_right inf_le_left
  have z : A ⊔ B = d.quadrics := by
    rw [show B = C ⊓ d.quadrics from rfl,← sup_inf_assoc_of_le C (show A ≤ d.quadrics
      from d.products_le l),u.sup_eq_top,top_inf_eq]
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  unfold A at h k z
  rw [z,d.dim_quadrics,k.eq_bot,finrank_bot,d.products_dim l] at h
  obtain ⟨q,p,g⟩ := two_generators (show finrank ℂ B = 2 by omega)
  refine ⟨⟨a,b,q,p,l,?_⟩⟩
  intro w m
  rw [← z] at m
  obtain ⟨_,⟨v,rfl⟩,u,hu,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨c,i,rfl⟩ := g.covers u hu
  exact ⟨v,c,i,rfl⟩

namespace Table
variable {d : Chart t} (p : Table d)

def equations : Equations :=
  ⟨p.a.val,p.b.val,p.q.val,p.p.val,p.a.property,p.b.property,p.q.property,p.p.property⟩

theorem generated : d.quadrics ≤ LinearMap.range (p.equations.generators 0) := by
  intro w h
  obtain ⟨v,c,k,rfl⟩ := p.lift w h
  let x : binary 0 := ⟨(MvPolynomial.C c,MvPolynomial.C k),
    MvPolynomial.isHomogeneous_C _ _,MvPolynomial.isHomogeneous_C _ _⟩
  refine ⟨⟨(v.val,x.val),v.property,x.property⟩,?_⟩
  apply Subtype.ext
  change combine p.a.val p.b.val v.val + combine p.q.val p.p.val x.val =
    combine p.a.val p.b.val v.val + (c • p.q.val + k • p.p.val)
  congr 1
  apply Prod.ext <;> simp only [combine,x,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,MvPolynomial.smul_eq_C_mul]

theorem inside : p.equations.solutions 0 ≤ d.tensors := by
  intro w h
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := d.tensors)]
  exact (Submodule.mem_dualAnnihilator _).mpr fun x hx =>
    (Submodule.mem_dualAnnihilator _).mp h x (p.generated hx)

end Table

end Rank41.Ten

#print axioms Rank41.Ten.Chart.table
#print axioms Rank41.Ten.Table.inside

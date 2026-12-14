import VerticalPair

/-! # The ambient space of simultaneous symmetric tensors -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Chart
variable (d : Chart t)

def ambient : Submodule ℂ (Tensor 40) :=
  (⨅ c : V, t.sliceSpace.comap (LinearMap.applyₗ c)) ⊓
    symmetricForms.comap (shape 40 d.f) ⊓ symmetricForms.comap (shape 40 d.j)

theorem ambient_iff {T : Tensor 40} : T ∈ d.ambient ↔
    (∀ c, T c ∈ t.sliceSpace) ∧ Sym (shape 40 d.f T) ∧ Sym (shape 40 d.j T) := by
  simp only [ambient,Submodule.mem_inf,Submodule.mem_comap,Submodule.mem_iInf,and_assoc]
  exact Iff.rfl

theorem ambient_le : t.pool ≤ d.ambient := by
  intro T h
  have p := (t.pool_iff _).mp h
  exact d.ambient_iff.mpr ⟨p.2,symmetric d.f p.1,symmetric d.j p.1⟩

theorem ambient_cover {a b : binary 1} (l : PairBasis d.lines a b) :
    d.ambient ≤ (LinearMap.range (products a b)).dualAnnihilator.map (extend d.decode) := by
  intro T h
  obtain ⟨k,u,v⟩ := d.ambient_iff.mp h
  obtain ⟨w,e⟩ := polar_bij.2 (⟨_,u⟩,⟨_,v⟩)
  have f (c) : d.code (T c) = down 1 w c := by
    apply vectors_bij.1
    rw [d.coordinates]
    exact Prod.ext (LinearMap.congr_fun (congrArg (fun x => x.1.val) e.symm) c)
      (LinearMap.congr_fun (congrArg (fun x => x.2.val) e.symm) c)
  have q (c) : down 1 w c ∈ d.rows := ⟨_,k c,f c⟩
  refine ⟨w,?_,LinearMap.ext fun c => by rw [extend_at,← f,d.decode_at (k c)]⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨⟨y,z⟩,rfl⟩ := line_onto x
  rw [products_eq,map_add,← down_at,← down_at,
    (Submodule.mem_dualCoannihilator _).mp l.first _ (q y),
    (Submodule.mem_dualCoannihilator _).mp l.second _ (q z),zero_add]

theorem ambient_dim : finrank ℂ d.ambient ≤ 12 := by
  obtain ⟨a,b,l⟩ := two_generators d.dim_lines
  have c := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (products a b))
  rw [d.products_dim l,dim_binary] at c
  exact (Submodule.finrank_mono (d.ambient_cover l)).trans ((Submodule.finrank_map_le _ _).trans
    (Nat.add_left_cancel (show 8 + finrank ℂ (LinearMap.range (products a b)).dualAnnihilator =
      8 + 12 from c)).le)

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.ambient_dim

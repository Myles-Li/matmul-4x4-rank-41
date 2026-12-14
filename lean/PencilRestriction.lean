import TwoRows
import PeakRank

/-! # Restricting an array of four-by-four operators to a hyperplane -/

noncomputable section
namespace Rank41.PlanePencil
open Module Matrix Rank41.Incidence

open Filter Motion

abbrev Op := End ℂ V
abbrev FieldMap := V →ₗ[ℂ] Op


variable {z : V} {A : FieldMap}

abbrev restricted (z : V) (A : FieldMap) := LinearMap.range (A.domRestrict (perp z))

def FullAt (z : V) (A : FieldMap) :=
  ∀ D : Submodule ℂ V, (∀ b, b ⬝ᵥ z = 0 → ∀ a, A b a ∈ D) → D = ⊤

def SimpleAt (z : V) (A : FieldMap) := finrank ℂ (restricted z A) ≤ 1

theorem restricted_mem {b} (h : b ⬝ᵥ z = 0) : A b ∈ restricted z A :=
  ⟨⟨b,(dotProduct_comm _ _).trans h⟩,rfl⟩

theorem FullAt.some_map (f : FullAt z A) : ∃ b, b ⬝ᵥ z = 0 ∧ A b ≠ 0 := by
  by_contra! bad
  have e := f ⊥ fun b m a => by rw [bad b m,LinearMap.zero_apply]; exact Submodule.zero_mem _
  have t := congrArg (fun S : Submodule ℂ V => finrank ℂ S) e
  simp at t

theorem SimpleAt.line (s : SimpleAt z A) {f} (m : f ∈ restricted z A) (nf : f ≠ 0) :
    restricted z A ≤ Submodule.span ℂ {f} :=
  (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
    (s.trans (finrank_span_singleton nf).ge)).ge

theorem FullAt.injective (f : FullAt z A) (s : SimpleAt z A)
    {J : Op} (m : J ∈ restricted z A) (nj : J ≠ 0) : Function.Injective J := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr
  apply LinearMap.range_eq_top.mp
  apply f
  intro b h a
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp (s.line m nj (restricted_mem h))
  rw [← e,LinearMap.smul_apply]
  exact ⟨c • a,map_smul _ _ _⟩

theorem stacked_rank (nz : z ≠ 0) (A : FieldMap) :
    rk ((dotLeft z).prod A) = 1 + finrank ℂ (restricted z A) := by
  let L := A.domRestrict (perp z)
  have e : (LinearMap.ker L).map (perp z).subtype = LinearMap.ker ((dotLeft z).prod A) := by
    ext x
    constructor
    · rintro ⟨u,h,rfl⟩
      exact LinearMap.mem_ker.mpr (Prod.ext (show dotLeft z u.val = 0 from u.property)
        (show A u.val = 0 from h))
    intro h
    have k : ((dotLeft z).prod A) x = 0 := h
    exact ⟨⟨_,congrArg Prod.fst k⟩,congrArg Prod.snd k,rfl⟩
  have t := ((dotLeft z).prod A).finrank_range_add_finrank_ker
  rw [← e,Submodule.finrank_map_subtype_eq,dimV] at t
  have a := L.finrank_range_add_finrank_ker
  rw [perp_dim nz] at a
  exact (show ∀ x y z : ℕ, x+y=4 → z+y=3 → x=1+z by intros; omega) _ _ _ t a

theorem simple_of_injective (p : ∀ b, b ⬝ᵥ z = 0 → A b ≠ 0 → Function.Injective (A b)) :
    SimpleAt z A := by
  apply invertible_line _ dimV.le
  rintro _ ⟨b,rfl⟩
  exact p _ ((dotProduct_comm _ _).trans b.property)

end Rank41.PlanePencil

#print axioms Rank41.PlanePencil.stacked_rank
#print axioms Rank41.PlanePencil.FullAt.injective

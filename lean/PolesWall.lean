import PolesTests

/-! # A missing row fills a two-by-three physical block -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Restriction Pencil

abbrev domain (y b : V) := (perp y ⊓ perp b : Submodule ℂ V)

theorem domain_dim (hy : r.y ≠ 0) {b : V} (m : FreeRow r.y b) :
    finrank ℂ (domain r.y b) = 2 := by
  obtain ⟨x,hx,nx⟩ := m
  have nb : b ≠ 0 := fun e => nx (by rw [e,zero_dotProduct])
  have l : perp b < perp r.y ⊔ perp b :=
    lt_of_le_of_ne le_sup_right (fun e => nx (e.ge (Submodule.mem_sup_left hx)))
  have a := Submodule.finrank_lt_finrank_of_lt l
  have c := (perp r.y ⊔ perp b : Submodule ℂ V).finrank_le.trans dimV.le
  have d := Submodule.finrank_sup_add_finrank_inf_eq (perp r.y) (perp b)
  rw [perp_dim nb] at a
  rw [perp_dim hy,perp_dim nb] at d
  exact (show ∀ a b : ℕ, 3 < a → a ≤ 4 → a+b = 3+3 → b = 2 by intros; omega) _ _ a c d

theorem full_block {H : T →ₗ[ℂ] Mat4} {D : Submodule ℂ V}
    (dim : finrank ℂ D = 2) (inj : Function.Injective H)
    (col : ∀ x, H x ∈ columnsIn D) {v : V} (nv : v ≠ 0)
    (kill : ∀ x, H x *ᵥ v = 0) (M : Mat4) (m : M ∈ columnsIn D)
    (z : M *ᵥ v = 0) : M ∈ LinearMap.range H := by
  let T₀ := columnsIn D
  let A := (atCol v).domRestrict T₀
  have large : D ≤ LinearMap.range A := by
    intro a ha
    obtain ⟨w,k⟩ := normalized_dot nv
    refine ⟨⟨_,outer_columns ha w⟩,?_⟩
    change vecMulVec a w *ᵥ v = a
    rw [outer_apply,dotProduct_comm,k,one_smul]
  have lo := Submodule.finrank_mono large
  rw [dim] at lo
  have d : finrank ℂ T₀ = 8 := by unfold T₀; rw [columns_dim,dim]
  have hi := A.finrank_range_add_finrank_ker
  rw [d] at hi
  have eq : LinearMap.range H = (LinearMap.ker A).map T₀.subtype := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩
      exact ⟨⟨_,col x⟩,kill x,rfl⟩
    rw [LinearMap.finrank_range_of_inj inj,dimT,Submodule.finrank_map_subtype_eq]
    exact (show ∀ a b : ℕ, 2 ≤ a → a+b = 8 → b ≤ 6 by intros; omega) _ _ lo hi
  exact eq.ge ⟨⟨_,m⟩,z,rfl⟩

namespace Contact
variable {u : r.pairSpace} {b v : V} (p : Contact r b u)
include p

theorem fills_row (h : hasRow r.F (hidden r u) v)
    {x w : V} (hx : x ∈ domain r.y b) (hw : v ⬝ᵥ w = 0) :
    vecMulVec x w ∈ LinearMap.range (r.physical b u) := by
  obtain ⟨nv,C,hC,a,rfl⟩ := h
  exact full_block (domain_dim r.g.toFrame.right_ne p.free) p.injective
    (fun t y => ⟨hitsY (physical_at p.physical t).1 y,hitsY (p.killed t) y⟩)
    nv (p.missing_row hC a) _ (outer_columns hx _)
      (by rw [outer_apply,dotProduct_comm,hw,zero_smul])

theorem invisible (h : hasRow r.F (hidden r u) v)
    {x w : V} (hx : x ∈ domain r.y b) (hw : v ⬝ᵥ w = 0)
    {i : Fin n} (m : i ∈ hidden r u) (a : i ∉ r.I) :
    r.F.right i (vecMulVec x w) = 0 := by
  obtain ⟨t,e⟩ := p.fills_row h hx hw
  have s := congrFun (physical_at p.physical t).2 i
  rw [e,shot_apply,send_apply,send_apply,zero_read m a,mul_zero] at s
  exact (mul_eq_zero.mp s).resolve_left (r.active_nonzero _ a)

end Contact

end Rank41.Poles

#print axioms Rank41.Poles.full_block
#print axioms Rank41.Poles.Contact.invisible


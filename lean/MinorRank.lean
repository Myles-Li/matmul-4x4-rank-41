import ExtnOperator

/-! # Rank preservation in the projected column family -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {A : V →ₗ[ℂ] X →ₗ[ℂ] Y}


omit [FiniteDimensional ℂ Y] in
theorem cancel {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (f : X →ₗ[ℂ] Y) (q : Y →ₗ[ℂ] Z) (d : rk f ≤ rk (q.comp f))
    (x : X) (e : q (f x) = 0) : f x = 0 := by
  have h : LinearMap.ker f ≤ LinearMap.ker (q.comp f) := by
    intro u hu
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp hu,map_zero]
  have a := Submodule.finrank_mono h
  have b := f.finrank_range_add_finrank_ker
  have c := (q.comp f).finrank_range_add_finrank_ker
  unfold rk at d
  exact (Submodule.eq_of_le_of_finrank_le h (by omega)).ge
    (show x ∈ LinearMap.ker (q.comp f) from e)

def modSpace (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) (U : Submodule ℂ Y) :=
  (LinearMap.llcomp ℂ X Y (Y ⧸ U) U.mkQ).comp A

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] in
theorem mod_iff {U : Submodule ℂ Y} {b : V} {x : X} :
    modSpace A U b x = 0 ↔ A b x ∈ U := Submodule.Quotient.mk_eq_zero _

theorem uniform {z : V} (p : ∀ b, rk (A b) ≤ rk (A z))
    {w : V} (m : rk (A z) ≤ rk (modSpace A (LinearMap.range (A z)) w)) :
    ∀ b, LinearMap.ker (A z) ≤ LinearMap.ker (A b) := by
  let U := LinearMap.range (A z)
  let B := modSpace A U
  intro b x hx
  have l (c : V) : A c x ∈ U := by
    apply vary_kernel (A z) (A c) _ (LinearMap.mem_ker.mp hx)
    exact Eventually.of_forall (fun t => by rw [← map_smul,← map_sub]; exact p _)
  have k (c : V) (d : rk (A z) ≤ rk (B c)) : A c x = 0 :=
    cancel (A c) U.mkQ ((p _).trans d) x ((Submodule.Quotient.mk_eq_zero U).mpr (l _))
  obtain ⟨t,e⟩ := (keep_rank (B w) (B b)).exists
  rw [← map_smul,← map_sub] at e
  have a := k _ (m.trans e)
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,k w m,smul_zero,sub_zero] at a
  exact a


theorem one_way (p : ∀ b, rk (A b) ≤ 1)
    {w : V} {u : X} (e : A w u ≠ 0) :
    (∀ b, LinearMap.ker (A w) ≤ LinearMap.ker (A b)) ∨
      (∀ b, LinearMap.range (A b) ≤ LinearMap.range (A w)) := by
  by_cases k : ∀ b, LinearMap.ker (A w) ≤ LinearMap.ker (A b)
  · exact Or.inl k
  push Not at k
  obtain ⟨c,h⟩ := k
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp h
  right
  rintro b _ ⟨v,rfl⟩
  rw [Extn.same_line _ (p w) e]
  exact Extn.fixed_image A p u w e x hx c nx b v

end Rank41.Minor

#print axioms Rank41.Minor.uniform

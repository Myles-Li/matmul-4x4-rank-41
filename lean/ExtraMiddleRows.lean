import ExtraStrongArc

/-! # Three independent rows along the fixed normal -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Arc
variable (f : Arc s)

theorem top_rank (p : Highest (s.H f.b f.v) f.a) :
    3 ≤ rk (projectRow (s.H f.b f.v) f.a) := by
  obtain ⟨c,h⟩ := normalized_dot f.line.nz
  rw [dotProduct_comm] at h
  let P := projectRow (s.H f.b f.v)
  have le : 6 ≤ rk ((P c).prod (P (-f.a))) := by
    have e : LinearIndependent ℂ (((P c).prod (P (-f.a))) ∘ slot) := f.limit_independent h
    have a : Submodule.span ℂ (Set.range (((P c).prod (P (-f.a))) ∘ slot)) ≤
        LinearMap.range ((P c).prod (P (-f.a))) :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨slot i,rfl⟩)
    have d := Submodule.finrank_mono a
    rw [finrank_span_eq_card e,Fintype.card_fin] at d
    exact d
  have v := le.trans ((rk_prod _ _).trans (Nat.add_le_add (p c) (p (-f.a))))
  omega

theorem limits (p : Highest (s.H f.b f.v) f.a) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → Fin 6),
      2 < Fintype.card ι ∧ LinearIndependent ℂ (fun i => vecMul f.a (f.limit (k i))) := by
  let P := projectRow (s.H f.b f.v) f.a
  obtain ⟨ι,k,h,e,w⟩ := exists_linearIndependent' ℂ (P ∘ slot)
  let _ := Fintype.ofInjective k h
  refine ⟨ι,inferInstance,k,?_,w⟩
  have eq : Submodule.span ℂ (Set.range slot) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card slots_independent,dimT,Fintype.card_fin])
  have l : LinearMap.range P ≤ Submodule.span ℂ (Set.range (P ∘ slot)) := by
    have a : Submodule.span ℂ (Set.range slot) ≤
        (Submodule.span ℂ (Set.range (P ∘ slot))).comap P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i,rfl⟩
    rintro _ ⟨x,rfl⟩
    exact a (eq.ge Submodule.mem_top)
  rw [← finrank_span_eq_card w,e]
  exact (f.top_rank p).trans (Submodule.finrank_mono l)

theorem middle_rows (p : Highest (s.H f.b f.v) f.a) :
    ∀ᶠ t in cofinite, f.Offers t 2 f.d := by
  classical
  obtain ⟨ι,fi,k,n,h⟩ := f.limits p
  let A (t : ℂ) (i : ι) := vecMul f.a (f.response t (k i))
  let u (i : ι) := vecMul f.a (f.limit (k i))
  let d (i : ι) := f.d + wt (k i)
  have m (i) : Runs (fun t => A t i) (d i) (u i) :=
    (f.response_runs (k i)).map (atRow f.a)
  obtain ⟨x,hx⟩ := leading_free (p := A) m h
  filter_upwards [regular_independence (p := A) m hx] with t ht
  let j (i : ι) : Pick := (k i,none)
  refine f.found j ?_ n ?_
  · apply LinearIndependent.of_comp ((-t) • (LinearMap.id : V →ₗ[ℂ] V))
    have e : ((-t) • (LinearMap.id : V →ₗ[ℂ] V)) ∘ (f.rowChoice t ∘ j) = A t := by
      funext i
      have a : vecMul (f.a + t • f.b) (f.response t (k i)) = 0 := f.killed _ _
      rw [add_vecMul,smul_vecMul] at a
      change (-t) • (vecMul f.b (f.response t (k i))) = _
      rw [neg_smul,← eq_neg_of_add_eq_zero_left a]
    rwa [e]
  intro i
  have a : wt (k i) ≤ 1 := by unfold wt; split <;> decide
  simp only [j,weight,Option.isSome_none,Bool.false_eq_true,if_false]
  omega

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.middle_rows

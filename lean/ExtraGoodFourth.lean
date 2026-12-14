import ExtraConcentrate

/-! # A fourth independent row at no extra degree -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem four_slots {H : T →ₗ[ℂ] Mat4} {η : V} (p : 4 ≤ rk (projectRow H η)) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → Fin 6),
      3 < Fintype.card ι ∧ LinearIndependent ℂ (fun i => vecMul η (H (slot (k i)))) := by
  let P := projectRow H η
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
  exact p.trans (Submodule.finrank_mono l)


def Broad (s : Split r) (b : V) :=
  ∀ B ∈ r.onPlane b, B ≠ 0 → ∃ η, 4 ≤ rk (projectRow (s.H b B) η)

namespace Arc
variable (f : Arc s)

include f in
theorem broad_open (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y) :
    ∃ W, General W ∧ ∀ b, W b → Broad s b := by
  obtain ⟨t,h⟩ := f.spanning fp fq
  obtain ⟨η,m⟩ := f.together fp fq h
  obtain ⟨ι,fi,k,d,w⟩ := four_slots m
  let p := GoodRows s k (fun _ => η)
  have g : General p := row_open f.trial
    ⟨_,f.unique t,f.u t,f.finite t,f.nz t,w⟩
  refine ⟨_,g,?_⟩
  intro b hb B y z
  have u := GoodRows.apply hb y z
  let P := projectRow (s.H b B) η
  have l : Submodule.span ℂ (Set.range (P ∘ slot ∘ k)) ≤ LinearMap.range P :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨slot (k i),rfl⟩)
  have e := Submodule.finrank_mono l
  rw [finrank_span_eq_card (show LinearIndependent ℂ (P ∘ slot ∘ k) from u)] at e
  exact ⟨η,Nat.le_trans d e⟩

theorem all_rows (p : Highest (s.H f.b f.v) f.a) (v : Broad s f.b) :
    ∀ᶠ t in cofinite, f.Offers t 3 f.d := by
  classical
  obtain ⟨η,z⟩ := v f.v f.base f.nv
  obtain ⟨ι,fi,k,n,h⟩ := four_slots (z.trans (p η))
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

#print axioms Rank41.Extra.Arc.broad_open
#print axioms Rank41.Extra.Arc.all_rows

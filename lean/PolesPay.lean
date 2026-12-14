import PolesSurj

/-! # Local factors that account for each missing row -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {r : Radial 40}


open Pencil
open scoped Classical

def groups (r : Radial 40) : Finset (Finset (Fin 40)) :=
  Finset.univ.filter fun s => Nonempty (Row r s)

variable {s t : Finset (Fin 40)}

theorem groups_iff : s ∈ groups r ↔ Nonempty (Row r s) := by simp [groups]

theorem groups_le (two : r.I.card = 2) (g : r.Covered)
    (e : Eligible (entries r.A) (entries r.N)) : (groups r).card ≤ 9 := by
  have d : (groups r : Set (Finset (Fin 40))).PairwiseDisjoint id := by
    intro a ha b hb ne
    obtain ⟨p⟩ := groups_iff.mp ha
    obtain ⟨q⟩ := groups_iff.mp hb
    exact p.disj q ne
  have l : (groups r).biUnion id ⊆ r.Iᶜ := by
    intro i hi
    obtain ⟨s,hs,j⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨p⟩ := groups_iff.mp hs
    exact Finset.mem_compl.mpr (p.active ⟨_,j⟩)
  have a := Finset.card_le_card l
  rw [Finset.card_biUnion d] at a
  have b : ∑ _ ∈ groups r, 4 ≤ ∑ i ∈ groups r, (id i).card := Finset.sum_le_sum
    (fun i hi => (groups_iff.mp hi).elim fun p => p.four g e)
  rw [Finset.sum_const,smul_eq_mul] at b
  have h := r.I.card_compl_add_card
  rw [Fintype.card_fin] at h
  omega

theorem Row.invisible {u : r.pairSpace} (two : r.I.card = 2) (p : Row r s) (q : Row r s)
    (k : q.C ∈ testsOn r.F (hidden r u)) : p.C ∈ testsOn r.F (hidden r u) := by
  have a : finrank ℂ (tests r s) ≤ 1 := by
    rw [q.eq]
    exact tests_small (by decide) two q.nv
  have b : Submodule.span ℂ {q.C} = tests r s :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr q.test)
      (a.trans (finrank_span_singleton q.nonzero).ge)
  exact ((Submodule.span_singleton_le_iff_mem _ _).mpr k) (b.ge p.test)

namespace Family
variable (f : Family r)

def component (i : Fin 40) (x : ℂ) := word r (f.u x) i

theorem component_runs (i : Fin 40) :
    Runs (f.component i) f.d (word r f.v i) :=
  (f.curve.map (word r)).map (LinearMap.proj i)

def Pays (s : Finset (Fin 40)) (m : ℕ) : Prop :=
  ∃ (p : Row r s) (g : ℂ → ℂ) (e : ℂ), Runs g m e ∧ e ≠ 0 ∧
    ∀ a, ∃ i : Fin 40, p.weight i ≠ 0 ∧ DivAt g (f.component i) a

theorem easy_payment (full : Function.Surjective (syn r f.v)) (p : Row r s) :
    f.Pays s f.d := by
  have ex : ∃ i, p.weight i ≠ 0 ∧ word r f.v i ≠ 0 := by
    by_contra! no
    have e : p.C ∈ testsOn r.F (hidden r f.v) := fun i hi => by_contradiction fun h =>
      hi (hidden_iff.mpr (no i h))
    have a := syn_dim f.v
    rw [rk,LinearMap.range_eq_top.mpr full,finrank_top,dimM] at a
    have l := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr e)
    rw [finrank_span_singleton p.nonzero] at l
    exact (show ∀ a : ℕ, 16+a = 16 → 1 ≤ a → False by intros; omega) _ a l
  obtain ⟨i,n,x⟩ := ex
  exact ⟨p,_,_,f.component_runs i,x,fun a => ⟨_,n,DivAt.self _ _⟩⟩

end Family

end Rank41.Poles

#print axioms Rank41.Poles.groups_le
#print axioms Rank41.Poles.Family.easy_payment


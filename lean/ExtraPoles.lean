import ExtraFull

/-! # Charging only row groups that occur along the arc -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r}

namespace Arc
variable (f : Arc s)


open scoped Classical
variable {J : Finset (Fin 40)}

def due : Finset (Finset (Fin 40)) :=
  Finset.univ.filter fun J => ∃ (p : Row r J) (t : ℂ), p.C ∈ s.lost (f.u t)

theorem due_iff : J ∈ f.due ↔ ∃ (p : Row r J) (t : ℂ), p.C ∈ s.lost (f.u t) := by
  simp [due]

theorem due_sub : f.due ⊆ groups r := by
  intro J h
  obtain ⟨p,_⟩ := f.due_iff.mp h
  exact groups_iff.mpr ⟨p⟩

theorem due_cap (a : Eligible (entries r.A) (entries r.N)) : f.due.card ≤ 9 :=
  (Finset.card_le_card f.due_sub).trans (groups_le f.trial.two f.trial.g.cov a)

theorem pays_off {p : Row r J} {t : ℂ} (lost : p.C ∈ s.lost (f.u t))
    {i : Fin 40} (h : p.weight i ≠ 0) : i ∉ s.block :=
  fun k => h (lost i (fun e => (Finset.mem_sdiff.mp e).2 k))

theorem label {p : Row r J} {t : ℂ} (lost : p.C ∈ s.lost (f.u t))
    (full : Function.Surjective (s.Z f.v)) :
    ∃ i : Fin 40, p.weight i ≠ 0 ∧ word r f.v i ≠ 0 := by
  by_contra! no
  have k : p.C ∈ s.lost f.v := by
    intro i hi
    by_contra n
    exact hi (Finset.mem_sdiff.mpr ⟨hidden_iff.mpr (no i n),f.pays_off lost n⟩)
  rw [(s.onto_iff f.v).mp full,Submodule.mem_bot] at k
  exact p.nonzero k

def component (i : Fin 40) (x : ℂ) := word r (f.u x) i

theorem component_runs (i : Fin 40) :
    Runs (f.component i) f.d (word r f.v i) :=
  (f.curve.map (word r)).map (LinearMap.proj i)

def Pays (J : Finset (Fin 40)) (m : ℕ) : Prop :=
  ∃ (p : Row r J) (g : ℂ → ℂ) (e : ℂ), Runs g m e ∧ e ≠ 0 ∧
    ∀ a, ∃ i : Fin 40, p.weight i ≠ 0 ∧ DivAt g (f.component i) a


theorem simple (full : Function.Surjective (s.Z f.v)) (k : J ∈ f.due) : f.Pays J f.d := by
  obtain ⟨p,t,h⟩ := f.due_iff.mp k
  obtain ⟨i,n,x⟩ := f.label h full
  exact ⟨p,_,_,f.component_runs i,x,fun a => ⟨_,n,DivAt.self _ _⟩⟩

theorem collect (G : Finset (Finset (Fin 40))) (m : ℕ)
    (b : ∀ s ∈ G, f.Pays s m) :
    ∃ (g : ℂ → ℂ) (e : ℂ), Runs g (G.card*m) e ∧ e ≠ 0 ∧
      ∀ s ∈ G, ∃ p : Row r s, ∀ a, ∃ i, p.weight i ≠ 0 ∧ DivAt g (f.component i) a := by
  induction G using Finset.induction_on with
  | empty => exact ⟨_,_,by rw [Finset.card_empty,zero_mul]; exact Runs.const 1,
      one_ne_zero,by simp⟩
  | @insert s G hs ih =>
    obtain ⟨p,g,e,hg,ne,k⟩ := b s (by simp)
    obtain ⟨u,v,hu,nv,w⟩ := ih (fun i hi => b i (Finset.mem_insert_of_mem hi))
    rw [Finset.card_insert_of_notMem hs,add_mul,one_mul,add_comm]
    refine ⟨_,_,hg.smul hu,mul_ne_zero ne nv,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · refine ⟨p,?_⟩
      intro a
      obtain ⟨i,z,n⟩ := k a
      exact ⟨i,z,n.multiply hu.curve⟩
    obtain ⟨q,jq⟩ := w j h
    refine ⟨q,?_⟩
    intro a
    obtain ⟨i,z,n⟩ := jq a
    refine ⟨i,z,?_⟩
    change DivAt (fun t => g t * u t) _ _
    simpa only [mul_comm] using n.multiply hg.curve

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.label
#print axioms Rank41.Extra.Arc.simple
#print axioms Rank41.Extra.Arc.collect

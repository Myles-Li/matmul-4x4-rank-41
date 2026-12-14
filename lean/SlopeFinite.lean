import SlopeParameter

/-! # Only finitely many regular directions in a family with spanning triples -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart

def Spreading := ∀ a b c : ℂ, a ≠ b → a ≠ c → b ≠ c →
  d.planeAt a ⊔ d.planeAt b ⊔ d.planeAt c = ⊤

def usable := {a : ℂ | ∃ Z, (d.tilt a).Regular Z}

variable {d}

theorem finite_marked (p : d.Spreading) (s : Finset (Fin 40)) :
    {a | d.Marked a s}.Finite := by
  classical
  by_contra n
  have get (q : Finset ℂ) : ∃ a, d.Marked a s ∧ a ∉ q := by
    by_contra! k
    exact n (q.finite_toSet.subset (fun _ h => k _ h))
  obtain ⟨a,u,_⟩ := get ∅
  obtain ⟨b,v,k⟩ := get {a}
  obtain ⟨c,w,l⟩ := get {a,b}
  obtain ⟨e,x,o⟩ := get {a,b,c}
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at k l o
  have h := p a b c (Ne.symm k) (Ne.symm l.1) (Ne.symm l.2)
  have y : Budget r.F s := by
    obtain ⟨Z,g,m⟩ := x
    apply budget_of_full g m
    apply top_unique
    rw [← h]
    exact sup_le (sup_le (u.full (Ne.symm o.1)) (v.full (Ne.symm o.2.1))) (w.full (Ne.symm o.2.2))
  exact y.no_four r.correct u.heavy v.heavy w.heavy x.heavy h
    (p a b e (Ne.symm k) (Ne.symm o.1) (Ne.symm o.2.1)) (p a c e (Ne.symm l.1) (Ne.symm o.1) (Ne.symm o.2.2))
    (p b c e (Ne.symm l.2) (Ne.symm o.2.1) (Ne.symm o.2.2))

theorem finite_usable (p : d.Spreading) : d.usable.Finite := by
  classical
  apply (Set.finite_iUnion (finite_marked p)).subset
  rintro a ⟨Z,g⟩
  obtain ⟨w,h⟩ := ((t.pool_iff _).mp g.cut_mem.1).1.2.2
  let s := r.I ∪ Finset.univ.filter (fun i => w i ≠ 0)
  refine Set.mem_iUnion.mpr ⟨s,Z,g,Finset.subset_union_left,w,h,?_⟩
  intro i k
  simp [s,k]

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.finite_usable

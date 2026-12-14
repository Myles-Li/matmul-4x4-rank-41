import PolesPay

/-! # Accounting for all row groups at once -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {r : Radial 40}


open Pencil
open scoped Classical

namespace Family
variable (f : Family r)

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

theorem pay_bound (two : r.I.card = 2)
    (a : Eligible (entries r.A) (entries r.N)) (o : RowsOpen r.F f.z)
    {m : ℕ} (pay : ∀ s ∈ groups r, f.Pays s m) :
    12*f.d ≤ (groups r).card*m+32 := by
  obtain ⟨g,e,c,ne,k⟩ := f.collect (groups r) m pay
  obtain ⟨x⟩ := f.extra two
  apply x.lower two (f.surj two a o) c (nonzero_generic c ne).exists
  intro t
  by_cases sur : Function.Surjective (syn r (f.u t))
  · exact CoversAt.full outBasis f.syn_runs c.curve sur
  obtain ⟨rank,v,y,nv,ny,h,j⟩ := (f.finite t).loss (by decide) two o
    ⟨f.line.yz,f.line.zero_at t⟩ sur
  let q : Row r (group r v) := ⟨v,y,nv,ny,rfl,h⟩
  obtain ⟨p,hp⟩ := k _ (groups_iff.mpr ⟨q⟩)
  obtain ⟨i,ni,hg⟩ := hp t
  have outside : r.F.output i ∉ LinearMap.range (syn r (f.u t)) := by
    rintro ⟨u,hu⟩
    apply ni
    rw [Row.weight,← hu,pairing_swap]
    exact syn_test (p.invisible two q j) _
  exact CoversAt.loss outBasis f.syn_runs rank outside (x := Pi.single i 1)
    (fun t => syn_single _ _) hg

theorem four_needed (two : r.I.card = 2)
    (a : Eligible (entries r.A) (entries r.N)) (o : RowsOpen r.F f.z)
    (pay : ∀ s : Finset (Fin 40), s.card = 4 → Row r s → f.Pays s (f.d-3)) : False := by
  have d := f.degree
  by_cases short : (groups r).card ≤ 1
  · have k := f.pay_bound two a o (m := f.d)
      (fun s hs => (groups_iff.mp hs).elim fun p => f.easy_payment (f.surj two a o) p)
    have l := Nat.mul_le_mul_right f.d short
    omega
  have j := f.pay_bound two a o (m := f.d-3) (by
    intro s hs
    obtain ⟨p⟩ := groups_iff.mp hs
    obtain ⟨t,ht,ne⟩ : ∃ t ∈ groups r, s ≠ t := by
      by_contra! bad
      apply short
      apply le_trans (Finset.card_le_card (show groups r ⊆ {s} from
        fun t h => Finset.mem_singleton.mpr (bad t h).symm))
      simp
    obtain ⟨q⟩ := groups_iff.mp ht
    exact pay s (p.exact_four q (by decide) f.inf.cov a ne) p)
  have l := Nat.mul_le_mul_right (f.d-3) (groups_le two f.inf.cov a)
  omega

end Family

end Rank41.Poles

#print axioms Rank41.Poles.Family.pay_bound
#print axioms Rank41.Poles.Family.four_needed


import SlcFaithful

/-! # Eight projective lines cannot have only multiple incidences -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {ι : Type} [DecidableEq ι]

structure Incidences (I : Finset ι) (B : Finset ι → Prop) : Prop where
  eight : I.card = 8
  inside : ∀ J, B J → J ⊆ I
  size : ∀ J, B J → 3 ≤ J.card
  cover : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ J, B J ∧ i ∈ J ∧ j ∈ J
  unique : ∀ J, B J → ∀ K, B K → ∀ i ∈ J, i ∈ K → ∀ j ∈ J, j ∈ K → i ≠ j → J = K

namespace Incidences
variable {I : Finset ι} {B : Finset ι → Prop} (h : Incidences I B)
include h

theorem partition {i : ι} (hi : i ∈ I) :
    ∃ C : Finset (Finset ι), (∀ J ∈ C, B J ∧ i ∈ J) ∧
      (∀ j ∈ I, j ≠ i → ∃ J ∈ C, j ∈ J) ∧
      (∑ J ∈ C, (J.card - 1)) = 7 ∧ C.card ≤ 3 := by
  classical
  let C := I.powerset.filter (fun J => B J ∧ i ∈ J)
  have valid (J) (m : J ∈ C) : B J ∧ i ∈ J := (Finset.mem_filter.mp m).2
  have cover (j) (hj : j ∈ I) (ne : j ≠ i) : ∃ J ∈ C, j ∈ J := by
    obtain ⟨J,p,q,u⟩ := h.cover i hi j hj ne.symm
    exact ⟨J,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (h.inside _ p),p,q⟩,u⟩
  have dis : Set.PairwiseDisjoint (↑C : Set (Finset ι)) (fun J : Finset ι => J.erase i) := by
    intro J hj K hk ne
    obtain ⟨bj,m⟩ := valid J hj
    obtain ⟨bk,n⟩ := valid K hk
    apply Finset.disjoint_left.mpr
    intro j u v
    have a := Finset.mem_erase.mp u
    exact ne (h.unique J bj K bk i m n j a.2 (Finset.mem_erase.mp v).2 a.1.symm)
  have eq : C.biUnion (fun J => J.erase i) = I.erase i := by
    ext j
    rw [Finset.mem_biUnion,Finset.mem_erase]
    constructor
    · rintro ⟨J,p,q⟩
      have a := Finset.mem_erase.mp q
      exact ⟨a.1,h.inside _ (valid J p).1 a.2⟩
    rintro ⟨ne,m⟩
    obtain ⟨J,b,k⟩ := cover j m ne
    exact ⟨J,b,Finset.mem_erase.mpr ⟨ne,k⟩⟩
  have sum : (∑ J ∈ C, (J.card - 1)) = 7 := by
    calc
      _ = ∑ J ∈ C, (J.erase i).card := Finset.sum_congr rfl
        (fun J hJ => (Finset.card_erase_of_mem (valid J hJ).2).symm)
      _ = 7 := by rw [← Finset.card_biUnion dis,eq,Finset.card_erase_of_mem hi,h.eight]
  have low : (∑ _J ∈ C, 2) ≤ ∑ J ∈ C, (J.card - 1) :=
    Finset.sum_le_sum (fun J m => by have := h.size J (valid J m).1; omega)
  rw [Finset.sum_const,smul_eq_mul,sum] at low
  exact ⟨C,valid,cover,sum,by omega⟩

theorem all : B I := by
  have e := h.eight
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  obtain ⟨C,v,_,sum,d⟩ := h.partition hi
  obtain ⟨J,m,big⟩ : ∃ J ∈ C, 4 ≤ J.card := by
    by_contra! bad
    have q : (∑ J ∈ C, (J.card-1)) ≤ ∑ _J ∈ C, 2 :=
      Finset.sum_le_sum (fun J p => by have := bad J p; omega)
    rw [sum,Finset.sum_const,smul_eq_mul] at q
    omega
  have bj := (v J m).1
  have sub := h.inside J bj
  by_cases eq : J = I
  · rwa [← eq]
  obtain ⟨j,hj,nj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_lt_card (show J ⊂ I from lt_of_le_of_ne sub eq))
  obtain ⟨D,a,p,_,c⟩ := h.partition hj
  have q (x : ι) : ∃ K ∈ D, x ∈ J → x ∈ K := by
    by_cases xj : x ∈ J
    · obtain ⟨K,mk,nk⟩ := p x (sub xj) (fun l => nj (l ▸ xj))
      exact ⟨K,mk,fun _ => nk⟩
    obtain ⟨K,mk,_⟩ := p i hi (fun l => nj (l ▸ (v J m).2))
    exact ⟨K,mk,fun t => False.elim (xj t)⟩
  choose f mf kf using q
  obtain ⟨x,mx,y,my,nxy,xy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by omega : D.card < J.card) (f := f) (fun x _ => mf x)
  have t := h.unique J bj (f x) (a _ (mf x)).1 x mx (kf x mx) y my
    (by rw [xy]; exact kf y my) nxy
  exact False.elim (nj (t.symm ▸ (a _ (mf x)).2))

end Incidences
end Rank41.Slc

#print axioms Rank41.Slc.Incidences.all

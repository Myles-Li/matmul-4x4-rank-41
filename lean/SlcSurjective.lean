import SlcRoots

/-! # Surjectivity of the row correction -/

noncomputable section
namespace Rank41.Slc.Axes
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {n : ℕ} {r : Radial n} {s : Section r}
    {z : Axes s} {I : Finset (Fin n)}

namespace Low
variable (h : z.Low I)
include h

theorem two_roots {q : V} {i j : Fin n} (hi : i ∈ s.roots I q)
    (hj : j ∈ s.roots I q) (ne : i ≠ j) (yq : r.y ⬝ᵥ q = 0) : q ∈ ray s.p :=
  by_contradiction fun m => ne (Finset.card_le_one_iff.mp (h.few_roots m yq) hi hj)

theorem same {q v : V} (nq : q ∉ ray s.p) (nv : v ∉ ray s.p) {i j : Fin n}
    (iq : i ∈ s.roots I q) (iv : i ∈ s.roots I v) (jq : j ∈ s.roots I q)
    (jv : j ∈ s.roots I v) (ne : i ≠ j) : s.roots I q = s.roots I v := by
  have a : r.y ⬝ᵥ q ≠ 0 := fun u => nq (h.two_roots iq jq ne u)
  have b : r.y ⬝ᵥ v ≠ 0 := fun u => nv (h.two_roots iv jv ne u)
  let d := (r.y ⬝ᵥ q) / (r.y ⬝ᵥ v)
  have nd : d ≠ 0 := div_ne_zero a b
  have in_both {k : Fin n} (x : k ∈ s.roots I q) (y : k ∈ s.roots I v) :
      k ∈ s.roots I (q - d • v) := by
    obtain ⟨t,u⟩ := s.root_iff.mp x
    have e := (s.root_iff.mp y).2
    exact s.root_iff.mpr ⟨t,by simp [u,e]⟩
  have z : r.y ⬝ᵥ (q - d • v) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,show d = _ from rfl,
      div_mul_cancel₀ _ b,sub_self]
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp
    (h.two_roots (in_both iq iv) (in_both jq jv) ne z)
  have eq := congrArg s.word e
  rw [map_smul,s.root_at_p,smul_zero,map_sub,eq_comm,sub_eq_zero] at eq
  ext k
  simp [s.root_iff,eq,nd]

theorem impossible : False := by
  let B (J : Finset (Fin n)) := ∃ q, q ∉ ray s.p ∧ 2 ≤ J.card ∧ J = s.roots I q
  have a : Incidences I B := by
    refine ⟨h.eight,?_,?_,?_,?_⟩
    · rintro J ⟨q,_,_,rfl⟩
      exact s.roots_sub _ _
    · rintro J ⟨q,_,k,rfl⟩
      exact h.many k
    · intro i hi j hj ne
      obtain ⟨q,nq,x,y⟩ := root_pair (s.coeff i) (s.coeff j) s.p
      have u : i ∈ s.roots I q := s.root_iff.mpr ⟨hi,x⟩
      have v : j ∈ s.roots I q := s.root_iff.mpr ⟨hj,y⟩
      exact ⟨_,⟨q,nq,Finset.one_lt_card.mpr ⟨_,u,_,v,ne⟩,rfl⟩,u,v⟩
    rintro _ ⟨q,nq,_,rfl⟩ _ ⟨v,nv,_,rfl⟩ i hi hv j hj hu ne
    exact h.same nq nv hi hv hj hu ne
  obtain ⟨q,nq,_,e⟩ := a.all
  apply h.not_all_zero nq
  intro M m
  apply h.det M m
  intro i hi
  rw [(s.root_iff.mp (e.le hi)).2,mul_zero]

end Low

theorem onto (z : Axes s) (two : r.I.card = 2) (np : ¬ r.HasPair) :
    Function.Surjective (z.R.domRestrict s.L) := by
  by_contra no
  have ne : LinearMap.range (z.R.domRestrict s.L) ≠ ⊤ := fun h =>
    no (LinearMap.range_eq_top.mp h)
  have d := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ne)
  rw [finrank_top,dimV] at d
  obtain ⟨I,h⟩ := z.detector
  exact Low.impossible (show z.Low I from ⟨h,two,np,Nat.le_of_lt_succ d⟩)

theorem W_dim (z : Axes s) (two : r.I.card = 2) (np : ¬ r.HasPair) :
    6 ≤ finrank ℂ z.W := by
  have k := z.counts
  rw [rk,LinearMap.range_eq_top.mpr (z.onto two np),finrank_top,dimV] at k
  have d := s.lower
  rw [← k] at d
  exact Nat.le_of_add_le_add_left d

end Rank41.Slc.Axes

#print axioms Rank41.Slc.Axes.onto
#print axioms Rank41.Slc.Axes.W_dim

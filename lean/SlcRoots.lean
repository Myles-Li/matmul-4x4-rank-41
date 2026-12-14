import SlcCoordinates
import SlcEight

/-! # The incidence sets of the detecting coordinates -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {n : ℕ} {r : Radial n} {s : Section r}

theorem root_pair (f g : V →ₗ[ℂ] ℂ) (p : V) :
    ∃ q, q ∉ ray p ∧ f q = 0 ∧ g q = 0 := by
  have a := (f.prod g).finrank_range_add_finrank_ker
  have l := (LinearMap.range (f.prod g)).finrank_le
  rw [finrank_prod,finrank_self] at l
  rw [dimV] at a
  by_contra! bad
  have sub : LinearMap.ker (f.prod g) ≤ ray p := by
    intro q h
    have e : (f q,g q) = (0,0) := h
    exact by_contradiction fun t => bad q t (Prod.mk.inj e).1 (Prod.mk.inj e).2
  have t := (Submodule.finrank_mono sub).trans (dim_ray p)
  omega

namespace Section
variable (s : Section r)

open scoped Classical in
def roots (I : Finset (Fin n)) (q : V) := I.filter (fun i => s.word q i = 0)

theorem root_iff {I : Finset (Fin n)} {q : V} {i : Fin n} :
    i ∈ s.roots I q ↔ i ∈ I ∧ s.word q i = 0 := by
  classical
  exact Finset.mem_filter

theorem roots_sub (I : Finset (Fin n)) (q : V) : s.roots I q ⊆ I :=
  fun _ h => (s.root_iff.mp h).1

theorem root_at_p : s.word s.p = 0 := by
  change (s.theta s.p).1 = _
  rw [theta_eq,s.bp,s.cp,s.yp,zero_smul,zero_smul,zero_smul,zero_add,zero_add]
  rfl

def coeff (i : Fin n) := (LinearMap.proj i).comp s.word

end Section

namespace Axes.Low
variable {z : Axes s} {I : Finset (Fin n)} (h : z.Low I)
include h

theorem vanish {q : V} (a : 2 ≤ (s.roots I q).card) :
    ∃ M ∈ z.W, M ≠ 0 ∧ Twv.diag r.F M (s.word q) = 0 := by
  let J := I \ s.roots I q
  let f : z.W →ₗ[ℂ] (↥J → ℂ) :=
    LinearMap.pi fun j => (r.F.left j.val).domRestrict z.W
  have d : J.card + 2 ≤ I.card := by
    have l := Finset.card_le_card (s.roots_sub I q)
    rw [show J = _ from rfl,Finset.card_sdiff_of_subset (s.roots_sub I q)]
    omega
  have k : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [finrank_pi,Fintype.card_coe]
    have u := h.size
    have b := h.high
    omega)
  obtain ⟨M,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  refine ⟨M.val,M.property,fun e => n (Subtype.ext e),h.det _ M.property q ?_⟩
  intro i hi
  by_cases v : i ∈ s.roots I q
  · rw [(s.root_iff.mp v).2,mul_zero]
  have j : i ∈ J := Finset.mem_sdiff.mpr ⟨hi,v⟩
  rw [show r.F.left i M.val = 0 from congrFun (LinearMap.mem_ker.mp m) ⟨i,j⟩,zero_mul]

theorem few_roots {q : V} (nq : q ∉ ray s.p) (a : r.y ⬝ᵥ q = 0) :
    (s.roots I q).card ≤ 1 := by
  by_contra! t
  obtain ⟨M,m,n,e⟩ := h.vanish t
  exact n (s.line_inj h.two h.no a nq m.1 e)

theorem eight : I.card = 8 := by
  have l := h.high
  have k := h.low
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  obtain ⟨q,nq,wi,yq⟩ := root_pair (s.coeff i) (dotLeft r.y) s.p
  let J := I.erase i
  let f : z.W →ₗ[ℂ] (↥J → ℂ) :=
    LinearMap.pi fun j => (r.F.left j.val).domRestrict z.W
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M m
    apply Subtype.ext
    apply s.line_inj h.two h.no yq nq M.property.1
    apply h.det _ M.property
    intro j hj
    by_cases e : j = i
    · rw [e,show s.word q i = 0 from wi,mul_zero]
    have u : j ∈ J := Finset.mem_erase.mpr ⟨e,hj⟩
    rw [show r.F.left j M.val = 0 from congrFun m ⟨j,u⟩,zero_mul]
  have c := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,Fintype.card_coe,show J = _ from rfl,Finset.card_erase_of_mem hi] at c
  have p := h.size
  omega

theorem many {q : V} (a : 2 ≤ (s.roots I q).card) : 3 ≤ (s.roots I q).card := by
  obtain ⟨M,m,nm,e⟩ := h.vanish a
  let J := s.roots I q
  let f : z.W →ₗ[ℂ] (↥J → ℂ) :=
    LinearMap.pi fun j => (r.F.left j.val).domRestrict z.W
  let g := ((atCol q).domRestrict z.W).prod f
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro N n
    have eq : (N.val *ᵥ q, f N) = (0,0) := n
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    have k := z.kill m nm e N.property u
    apply Subtype.ext
    apply h.read N.property
    intro i hi
    by_cases x : s.word q i = 0
    · exact congrFun v ⟨i,s.root_iff.mpr ⟨hi,x⟩⟩
    exact (mul_eq_zero.mp (congrFun k i)).resolve_right x
  have t := h.high.trans (LinearMap.finrank_le_finrank_of_injective inj)
  rw [finrank_prod,dimV,finrank_pi,Fintype.card_coe] at t
  exact Nat.le_of_add_le_add_left t

end Axes.Low
end Rank41.Slc

#print axioms Rank41.Slc.Axes.Low.eight
#print axioms Rank41.Slc.Axes.Low.many

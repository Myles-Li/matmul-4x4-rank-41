import SlcFaithful

/-! # Eight coordinates detect all products on the row kernel -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {n : ℕ} {r : Radial n} {s : Section r}

theorem choose_coords (D : Submodule ℂ (Words n)) :
    ∃ I : Finset (Fin n), I.card ≤ finrank ℂ D ∧ ∀ w ∈ D, (∀ i ∈ I, w i = 0) → w = 0 := by
  suffices ∀ d, finrank ℂ D ≤ d →
      ∃ I : Finset (Fin n), I.card ≤ d ∧ ∀ w ∈ D, (∀ i ∈ I, w i = 0) → w = 0 from
    this _ le_rfl
  intro d
  induction d generalizing D with
  | zero =>
    intro h
    have z : D = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact ⟨∅,by simp,fun _ m _ => (Submodule.mem_bot _).mp (z.le m)⟩
  | succ d ih =>
    intro h
    by_cases eq : D = ⊥
    · exact ⟨∅,by simp,fun _ m _ => (Submodule.mem_bot _).mp (eq.le m)⟩
    obtain ⟨w,m,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eq
    obtain ⟨i,ni⟩ := Function.ne_iff.mp nw
    let U := D ⊓ LinearMap.ker (LinearMap.proj i)
    have a : U < D := lt_of_le_of_ne inf_le_left (fun e => ni ((e.ge m).2))
    have t := Submodule.finrank_lt_finrank_of_lt a
    obtain ⟨I,c,k⟩ := ih U (by omega)
    exact ⟨insert i I,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ c),
      fun v hv f => k v ⟨hv,f i (Finset.mem_insert_self _ _)⟩
        (fun j m => f j (Finset.mem_insert_of_mem m))⟩

namespace Axes
variable (z : Axes s)

def W := s.L ⊓ LinearMap.ker z.R

theorem counts :
    rk (z.R.domRestrict s.L) + finrank ℂ z.W = finrank ℂ s.L := by
  have h := (z.R.domRestrict s.L).finrank_range_add_finrank_ker
  have eq : (LinearMap.ker (z.R.domRestrict s.L)).map s.L.subtype = z.W := by
    ext M
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property,hv⟩
    intro m
    exact ⟨⟨M,m.1⟩,m.2,rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq]
  exact h

structure Detects (I : Finset (Fin n)) : Prop where
  size : I.card ≤ 8
  det : ∀ M ∈ z.W, ∀ q, (∀ i ∈ I, r.F.left i M * s.word q i = 0) →
    Twv.diag r.F M (s.word q) = 0

theorem detector : ∃ I, z.Detects I := by
  let H := ((record r.F r.i r.j).comp (rowOuter s.p)).coprod z.F
  obtain ⟨I,c,k⟩ := choose_coords (LinearMap.range H)
  have h : finrank ℂ (V × V) = 8 := by rw [finrank_prod,dimV]
  refine ⟨I,c.trans (H.finrank_range_le.trans h.le),?_⟩
  intro M m q a
  apply k _ _ a
  obtain ⟨u,e⟩ := z.formula m.1 q
  rw [show z.R M = 0 from m.2,vecMulVec_zero,add_zero] at e
  exact ⟨(u,M *ᵥ q),e.symm⟩

theorem kill {M : Mat4} (m : M ∈ z.W) (nm : M ≠ 0) {q : V}
    (e : Twv.diag r.F M (s.word q) = 0) {N : Mat4} (h : N ∈ z.W) (k : N *ᵥ q = 0) :
    Twv.diag r.F N (s.word q) = 0 := by
  obtain ⟨v,t⟩ := z.formula h.1 q
  rw [k,map_zero,show z.R N = 0 from h.2,vecMulVec_zero,add_zero,add_zero] at t
  by_cases nv : v = 0
  · rw [t,nv,vecMulVec_zero,map_zero]
  apply False.elim
  apply nm
  apply s.pure_inj nv
  rw [← diag_record ((space_mem _).mp m.1).1,← t,commute,e,map_zero]


structure Low (I : Finset (Fin n))  : Prop extends z.Detects I where
  two : r.I.card = 2
  no : ¬r.HasPair
  few : rk (z.R.domRestrict s.L) ≤ 3

namespace Low
variable {z} {I : Finset (Fin n)} (h : z.Low I)
include h

theorem high : 7 ≤ finrank ℂ z.W := by
  have a := s.lower
  have b := z.counts
  have c := h.few
  omega

theorem read {M : Mat4} (m : M ∈ z.W) (a : ∀ i ∈ I, r.F.left i M = 0) : M = 0 := by
  have nu : z.u ∉ ray s.p := by
    intro u
    obtain ⟨c,t⟩ := Submodule.mem_span_singleton.mp u
    have f := z.bu
    rw [← t,dotProduct_smul,s.bp,smul_zero] at f
    exact zero_ne_one f
  exact s.line_inj h.two h.no z.yu nu m.1
    (h.det _ m _ (fun i hi => by rw [a _ hi,zero_mul]))

theorem low : finrank ℂ z.W ≤ I.card := by
  let L : z.W →ₗ[ℂ] (↥I → ℂ) := LinearMap.pi fun k => (r.F.left k.val).domRestrict z.W
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M eq
    exact Subtype.ext (h.read M.property (fun j m => congrFun eq ⟨j,m⟩))
  simpa using LinearMap.finrank_le_finrank_of_injective inj

theorem not_all_zero {q : V} (nq : q ∉ ray s.p)
    (a : ∀ M ∈ z.W, Twv.diag r.F M (s.word q) = 0) : False := by
  obtain ⟨N,m,nr⟩ : ∃ N ∈ s.L, z.R N ≠ 0 := by
    by_contra! zero
    have e : s.L ≤ z.W := fun N g => ⟨g,zero N g⟩
    have k := (Submodule.finrank_mono e).trans (h.low.trans h.size)
    exact (by decide : ¬ 10 ≤ 8) (s.lower.trans k)
  have e : z.W ≤ (LinearMap.ker ((atCol q).domRestrict s.L)).map s.L.subtype := by
    intro M g
    refine ⟨⟨M,g.1⟩,?_,rfl⟩
    change M *ᵥ q = 0
    have k := z.square m g.1 q
    rw [a _ g,map_zero,map_zero,show z.R M = 0 from g.2,vecMulVec_zero,zero_add,
      eq_comm,vecMulVec_eq_zero] at k
    exact k.resolve_right nr
  have t := Submodule.finrank_mono e
  rw [Submodule.finrank_map_subtype_eq] at t
  have u := ((atCol q).domRestrict s.L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (s.faithful nq),finrank_top,dimV] at u
  rw [← z.counts] at u
  exact (by decide : ¬ 4 ≤ 3)
    (Nat.le_of_add_le_add_right (u.le.trans (Nat.add_le_add h.few t)))

end Low
end Axes
end Rank41.Slc

#print axioms Rank41.Slc.Axes.Low.not_all_zero

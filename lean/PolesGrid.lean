import PolesAxis

/-! # The twenty-one symmetric products -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


abbrev Pair := {p : Fin 6 × Fin 6 // p.1 ≤ p.2}

def slot (i : Fin 6) : T :=
  (fun j => if i.val = j.val then 1 else 0,
    if i = 4 then 1 else 0, if i = 5 then 1 else 0)

def pick (i : Fin 6) : T →ₗ[ℂ] ℂ :=
  if h : i.val < 4 then coord ⟨_,h⟩
  else if i = 4 then (LinearMap.fst ℂ ℂ ℂ).comp tail else (LinearMap.snd ℂ ℂ ℂ).comp tail

theorem pick_eq (i j : Fin 6) : pick i (slot j) = if i = j then 1 else 0 := by
  unfold pick
  split_ifs with h a k l m
  all_goals
    simp only [slot,coord,LinearMap.comp_apply,head,tail,LinearMap.fst_apply,
      LinearMap.snd_apply,LinearMap.proj_apply]
    split <;> first | rfl | omega

abbrev xx : Pair := ⟨(4,4),le_rfl⟩
abbrev xp : Pair := ⟨(4,5),by decide⟩
abbrev pp : Pair := ⟨(5,5),le_rfl⟩

theorem pair_card : Fintype.card Pair = 21 := by decide

def wt (i : Fin 6) : ℕ := if i.val < 4 then 1 else 0

theorem wt_sum : ∑ p : Pair, (wt p.val.1 + wt p.val.2) = 28 := by decide

theorem extract (a : Pair → ℂ) (p : Pair) (h : p.val.1.val < 4)
    (z : ∀ i : Fin 4, ∑ q, a q •
      (coord i (slot q.val.1) • slot q.val.2 + coord i (slot q.val.2) • slot q.val.1) = 0) :
    a p = 0 := by
  let i : Fin 4 := ⟨_,h⟩
  have e := congrArg (pick p.val.2) (z i)
  have w (j : Fin 6) : coord i (slot j) = if p.val.1 = j then 1 else 0 := by
    change (if j.val = p.val.1.val then (1 : ℂ) else 0) = _
    simp [Fin.ext_iff,eq_comm]
  simp only [map_sum,map_zero,map_smul,map_add,pick_eq,w,smul_eq_mul] at e
  rw [Finset.sum_eq_single p] at e
  · by_cases b : p.val.1 = p.val.2
    · simp [b] at e
      exact e
    simpa [b] using e
  · intro q _ ne
    have h₁ := p.property
    have h₂ := q.property
    have t : p.val.1 ≠ q.val.1 ∨ p.val.2 ≠ q.val.2 := by
      by_contra! m
      exact ne (Subtype.ext (Prod.ext m.1.symm m.2.symm))
    have u : p.val.1 ≠ q.val.2 ∨ p.val.2 ≠ q.val.1 := by omega
    rcases t with t|t <;> rcases u with u|u <;> simp [t,u]
  · simp

theorem radial_sum {A : Type} [AddCommMonoid A] (f : Pair → A)
    (h : ∀ i : Pair, i.val.1.val < 4 → f i = 0) :
    ∑ i, f i = f xx + f xp + f pp := by
  rw [← Finset.sum_subset (Finset.subset_univ ({xx,xp,pp} : Finset Pair))]
  · have a : xx ≠ xp := by decide
    have b : xx ≠ pp := by decide
    have c : xp ≠ pp := by decide
    simp [a,b,c,add_assoc]
  intro i _ hi
  apply h
  obtain ⟨⟨i,j⟩,d⟩ := i
  simp only [Finset.mem_insert,Finset.mem_singleton,xx,xp,pp,Subtype.mk.injEq,
    Prod.mk.injEq] at hi
  change i.val < 4
  change i ≤ j at d
  omega

def squares (r : Radial n) (b : V) (p : Pair) : Words n :=
  read r (r.panel b (slot p.val.1)) * read r (r.panel b (slot p.val.2))

theorem panel_four (b : V) : r.panel b (slot 4) = r.X := by
  rw [show slot 4 = (0,1,0) by
    refine Prod.ext (funext fun i => ?_) (by simp [slot])
    change (if 4 = i.val then (1 : ℂ) else 0) = 0
    rw [if_neg (by omega)],r.panel_apply]
  simp

theorem panel_five (b : V) : r.panel b (slot 5) = r.P := by
  rw [show slot 5 = (0,0,1) by
    refine Prod.ext (funext fun i => ?_) (by simp [slot])
    change (if 5 = i.val then (1 : ℂ) else 0) = 0
    rw [if_neg (by omega)],r.panel_apply]
  simp

end Rank41.Poles

#print axioms Rank41.Poles.extract
#print axioms Rank41.Poles.radial_sum
#print axioms Rank41.Poles.wt_sum


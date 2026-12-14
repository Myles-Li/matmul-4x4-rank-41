import PolesContact

/-! # The independent products on every differentiable section -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


def Seen (w z : Words n) := ∀ i, w i = 0 → z i = 0

theorem unmask {w z : Words n} {α : Pair → Words n} {a : Pair → ℂ}
    (e : ∑ i, a i • (α i * w) = 0) (s : Seen w z) :
    ∑ i, a i • (α i * z) = 0 := by
  simp only [← smul_mul_assoc,← Finset.sum_mul] at e ⊢
  funext i
  exact mul_eq_zero.mpr ((mul_eq_zero.mp (congrFun e i)).imp_right (s i))

def polar (i : Fin 4) (q : Pair) : T :=
  coord i (slot q.val.1) • slot q.val.2 + coord i (slot q.val.2) • slot q.val.1

namespace Contact
variable {b : V} {u : r.pairSpace} (p : Contact r b u)
include p

theorem polar_move (c : V) {v : r.pairSpace}
    (k : ∀ x : T, r.shot b v x + send r.F (r.surface c x.1) u.val ∈ r.realWords)
    (i : Fin 4) (q : Pair) :
    probe (LinearMap.proj i) (out r.F (squares r b q * word r v)) =
      -(vecMul c (r.physical b u (polar i q))) := by
  rw [squares,p.square_move c k,map_neg,map_add,probe_outer,probe_outer,polar,
    map_add,map_smul,map_smul,vecMul_add,vecMul_smul,vecMul_smul]
  rfl

theorem independent (w : Words n) (s : Seen w (word r u))
    (t : ∀ c : V, ∃ v : r.pairSpace, Seen w (word r v) ∧
      ∀ x : T, r.shot b v x + send r.F (r.surface c x.1) u.val ∈ r.realWords) :
    LinearIndependent ℂ (fun q => squares r b q * w) := by
  rw [Fintype.linearIndependent_iff]
  intro a e
  have z (i : Fin 4) : ∑ q, a q • polar i q = 0 := by
    apply p.injective
    rw [map_zero]
    apply Matrix.vecMul_injective
    funext c
    obtain ⟨v,sv,mv⟩ := t c
    have h := congrArg (probe (LinearMap.proj i))
      (congrArg (out r.F) (unmask e sv))
    simp only [map_sum,map_smul,p.polar_move c mv,smul_neg,Finset.sum_neg_distrib,
      map_zero,neg_eq_zero] at h
    change vecMul c (r.physical b u (∑ q, a q • polar i q)) = vecMul c 0
    rw [vecMul_zero,← atRow_apply,map_sum,map_sum]
    simpa only [map_smul,atRow_apply] using h
  have z' (i : Pair) (hi : i.val.1.val < 4) : a i = 0 := extract a i hi z
  have d := unmask e s
  rw [radial_sum _ (fun i hi => by rw [z' i hi,zero_smul])] at d
  simp only [squares,xx,xp,pp,panel_four,panel_five] at d
  obtain ⟨h₁,h₂,h₃⟩ := radial_independent p.ne d
  intro i
  by_cases hi : i.val.1.val < 4
  · exact z' i hi
  have tri : i = xx ∨ i = xp ∨ i = pp := by
    obtain ⟨⟨i,j⟩,d⟩ := i
    simp only [xx,xp,pp,Subtype.mk.injEq,Prod.mk.injEq]
    change ¬ i.val < 4 at hi
    change i ≤ j at d
    omega
  rcases tri with rfl|rfl|rfl
  · exact h₁
  · exact h₂
  · exact h₃

theorem all_independent (sm : finrank ℂ r.simult = 12)
    (t : ∀ c, ∃ v, r.slice b v + r.slice c u = 0) :
    LinearIndependent ℂ (squares r b) := by
  simpa only [mul_one] using p.independent 1 (fun _ e => False.elim (one_ne_zero e)) (by
    intro c
    obtain ⟨v,h⟩ := t c
    exact ⟨v,fun _ e => False.elim (one_ne_zero e),p.shift sm c h⟩)

theorem visible_independent (h : r.Mobile b) :
    LinearIndependent ℂ (fun q => squares r b q * word r u) := by
  apply p.independent _ (fun _ e => e)
  intro c
  obtain ⟨v,hv,mv⟩ := h u p.physical c
  refine ⟨v,?_,mv⟩
  intro i hi
  exact mul_eq_zero.mpr ((mul_eq_zero.mp hi).imp_right (hv i))

end Contact

end Rank41.Poles

#print axioms Rank41.Poles.Contact.all_independent
#print axioms Rank41.Poles.Contact.visible_independent

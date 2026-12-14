import VerticalProduct

/-! # Both pure row maps vanish on the ten-dimensional kernel -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

theorem forbidden (q : d.Intact) {M : Mat4} (m : M ∈ v.input)
    {j : V} (nj : j ≠ 0) (blind : Blind r v.z v.silent (ray j)) {a b : ℂ}
    (x : Seven.decodeAt r v.s M = a • j) (y : Seven.decodeAt r v.w M = b • j)
    (n : a ≠ 0 ∨ b ≠ 0) : False := by
  have p : (b,-a) ≠ (0 : Two) := by
    intro h
    have k : -a = 0 := congrArg Prod.snd h
    exact n.elim (fun e => e (neg_eq_zero.mp k)) (fun e => e (congrArg Prod.fst h))
  obtain ⟨u,k,o⟩ := v.mixed_width q p
  have l := blind.enough
  rw [ray,finrank_span_singleton nj] at l
  have e := too_wide (show 9 ≤ finrank ℂ v.silent from (show ∀ i : ℕ, 10 ≤ i+1 → 9 ≤ i by intros;omega) _ l) v.nz
    ((dotProduct_comm _ _).trans v.norm)
    (show (a • rowColumn t d.f u + b • rowColumn t d.j u) ⬝ᵥ r.y = 0 by
      rw [dotProduct_comm,dotProduct_add,dotProduct_smul,dotProduct_smul,
        column_orthogonal,column_orthogonal,smul_zero,smul_zero,zero_add])
    (fun _ h => h.1.1.2) (fun _ h => v.product m h nj blind x y k)
  apply o
  rw [← away_ker p]
  change -a • rowColumn t d.f u - b • rowColumn t d.j u = 0
  rw [neg_smul,sub_eq_add_neg,← neg_add,e,neg_zero]

theorem zero (q : d.Intact) {M : Mat4} (m : M ∈ v.input) :
    Seven.decodeAt r v.s M = 0 ∧ Seven.decodeAt r v.w M = 0 := by
  by_cases a : Seven.decodeAt r v.s M = 0
  · refine ⟨a,?_⟩
    by_contra b
    obtain ⟨h,_⟩ := v.either_blind v.pw v.ps m b
    rw [inf_right_comm] at h
    exact v.forbidden q m b h (a.trans (zero_smul _ _).symm) (one_smul _ _).symm
      (Or.inr one_ne_zero)
  obtain ⟨h,l⟩ := v.either_blind v.ps v.pw m a
  obtain ⟨c,k⟩ := Submodule.mem_span_singleton.mp l
  exact (v.forbidden q m a h (one_smul _ _).symm k.symm (Or.inl one_ne_zero)).elim

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.zero

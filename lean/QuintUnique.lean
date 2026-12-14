import QuintLink

/-! # Uniqueness of the common linear relation -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

namespace Case
variable (a : Case r s)
include a


theorem remove {h k u v : V} (m : (h,k) ∈ r.E) (n : h ∉ r.W)
    (l : Link r u v) (d : 7 ≤ finrank ℂ (envelope r)) :
    ∃ c : ℂ, ∀ z ∈ ann r.W, (z ⬝ᵥ h) • (v - c • r.p) = (z ⬝ᵥ k) • (u - c • r.x) := by
  let f := pairing (vecMulVec r.p h - vecMulVec r.x k)
  let g := pairing (vecMulVec v h - vecMulVec u k)
  have eq (a b : V) (C : Mat4) :
      pairing (vecMulVec b h - vecMulVec a k) C = b ⬝ᵥ (C *ᵥ h) - a ⬝ᵥ (C *ᵥ k) := by
    rw [pairing_swap,map_sub,pairing_outer,pairing_outer]
  have kill {C : Mat4} (j : C ∈ envelope r) : f C = 0 ∧ g C = 0 := by
    unfold f g
    rw [eq,eq,(canonical r).edge a.front.cov m j,l.edge a.front.cov m j,sub_self,sub_self]
    exact ⟨rfl,rfl⟩
  obtain ⟨z,q,w⟩ := separate_vec n
  obtain ⟨y,b⟩ := dot_form r.q
  let A := vecMulVec y z
  have t : A ∈ rowsIn (ann r.W) :=
    outer_rows _ (ann_iff.mpr fun v e => (dotProduct_comm _ _).trans (w _ e))
  have nz : f A ≠ 0 := by
    unfold f A
    rw [eq,outer_apply,outer_apply,dotProduct_smul,dotProduct_smul,← b,← b,r.pure.qx,
      smul_zero,sub_zero,smul_eq_mul,dotProduct_comm z h]
    exact mul_ne_zero q r.pure.qp
  have cover : envelope r ⊔ Submodule.span ℂ {A} = rowsIn (ann r.W) := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le a.side
      ((Submodule.span_singleton_le_iff_mem _ _).mpr t))
    have s : envelope r < envelope r ⊔ Submodule.span ℂ {A} := lt_of_le_of_ne le_sup_left
      (fun e => nz (kill (e.ge (Submodule.mem_sup_right
        (Submodule.subset_span (Set.mem_singleton _))))).1)
    have p := row_ceiling (ann r.W)
    rw [a.plane] at p
    exact p.trans (Nat.succ_le_of_lt (d.trans_lt (Submodule.finrank_lt_finrank_of_lt s)))
  let c := g A / f A
  have scalar (C) (j : C ∈ rowsIn (ann r.W)) : g C = c * f C := by
    obtain ⟨B,hB,_,p,rfl⟩ := Submodule.mem_sup.mp (cover.ge j)
    obtain ⟨e,rfl⟩ := Submodule.mem_span_singleton.mp p
    have k0 : c * f A = g A := div_mul_cancel₀ _ nz
    rw [map_add,map_add,(kill hB).1,(kill hB).2,zero_add,zero_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,← k0]
    ring
  refine ⟨c,fun x hx => ?_⟩
  apply sub_eq_zero.mp
  apply dot_tests
  intro w
  have j := scalar _ (outer_rows w hx)
  unfold f g at j
  rw [eq,eq,outer_apply,outer_apply,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,dotProduct_comm v w,dotProduct_comm u w,dotProduct_comm r.p w,
    dotProduct_comm r.x w] at j
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul] at j ⊢
  linear_combination j

theorem unique {u v : V} (l : Link r u v) (d : 7 ≤ finrank ℂ (envelope r)) :
    ∃ c : ℂ, u = c • r.x ∧ v = c • r.p := by
  obtain ⟨h,k,m,n⟩ := a.extra
  obtain ⟨c,g⟩ := a.remove m n l d
  obtain ⟨z,t,w⟩ := separate_vec n
  have j := g z (ann_iff.mpr (fun b hb => (dotProduct_comm _ _).trans (w b hb)))
  rw [dotProduct_comm z h] at j
  let μ := (h ⬝ᵥ z)⁻¹ * (z ⬝ᵥ k)
  have eq : v - c • r.p = μ • (u - c • r.x) := by
    unfold μ
    rw [mul_smul,← j,inv_smul_smul₀ t]
  have y : u - c • r.x = 0 := by
    by_contra q
    have o : k - μ • h ∈ r.W := by
      rw [← ann_ann r.W]
      apply ann_iff.mpr
      intro b hb
      have p := g b hb
      rw [eq,smul_smul] at p
      rw [dotProduct_comm,dotProduct_sub,dotProduct_smul,smul_eq_mul,mul_comm]
      exact sub_eq_zero.mpr (smul_left_injective ℂ q p).symm
    exact q (a.outside m n μ o (eq ▸ l.reduce c))
  rw [y,smul_zero] at eq
  exact ⟨c,sub_eq_zero.mp y,sub_eq_zero.mp eq⟩

end Case

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.unique

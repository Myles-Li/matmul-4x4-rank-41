import FourPoints

/-! # Normalizing a pair of row maps at three marked points -/

noncomputable section
namespace Rank41.Radial.Six
open Module Matrix Rank41.Incidence

open Pencil Restriction
variable {n : ℕ} {r s : Radial n} {a : Fin 6 → V} (p : r.Six a)

include p


def factor : ℂ := (p.t 3 - p.t 4) / (p.t 3 - p.t 5)
def weight (i : Fin 6) : ℂ := p.factor * (p.t i - p.t 5) / (p.t i - p.t 4)

theorem apart {i j : Fin 6} (h : i ≠ j) : p.t i - p.t j ≠ 0 :=
  sub_ne_zero.mpr (p.distinct.ne h)

theorem factor_ne : p.factor ≠ 0 := div_ne_zero (p.apart (by decide)) (p.apart (by decide))

def Linked (x y : V) := ∃ u v : V, (u,v) ∈ r.E ∧
  v - p.t 4 • u = x ∧ p.factor • (v - p.t 5 • u) = y

theorem link_values {x y : V} (z : p.Linked x y) (i : Fin 6) (n : i ≠ 4) :
    a i ⬝ᵥ y = p.weight i * (a i ⬝ᵥ x) := by
  obtain ⟨u,v,e,rfl,rfl⟩ := z
  rw [dotProduct_smul,dotProduct_sub,dotProduct_smul,dotProduct_sub,dotProduct_smul,
    p.law _ _ _ e,smul_eq_mul,smul_eq_mul,smul_eq_mul,weight]
  field_simp [p.apart n]

theorem link_anchors {x y : V} (z : p.Linked x y) :
    a 4 ⬝ᵥ x = 0 ∧ a 5 ⬝ᵥ y = 0 ∧ a 3 ⬝ᵥ y = a 3 ⬝ᵥ x := by
  have d := p.link_values z 3 (by decide)
  have e : p.weight 3 = 1 := by
    rw [weight,factor,div_mul_cancel₀ _ (p.apart (by decide)),div_self (p.apart (by decide))]
  rw [e,one_mul] at d
  refine ⟨?_,?_,d⟩ <;> obtain ⟨u,v,h,rfl,rfl⟩ := z <;>
    simp [dotProduct_smul,dotProduct_sub,p.law _ _ _ h]

theorem linked_exists {x : V} (z : a 4 ⬝ᵥ x = 0) : ∃ y, p.Linked x y := by
  have l : r.delta (p.t 4) ≤ perp (a 4) := by
    rintro _ ⟨v,rfl⟩
    change a 4 ⬝ᵥ (v.val.2 - p.t 4 • v.val.1) = 0
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,p.law _ _ _ v.property,sub_self]
  have m := p.many.trans (r.dim_delta (p.t 4))
  have e := Submodule.eq_of_le_of_finrank_le l (by
    rw [perp_dim (p.nz 4)]
    exact (show ∀ a : ℕ, 7 ≤ 3*a → 3 ≤ a by intros; omega) _ m)
  obtain ⟨w,h⟩ := e.ge (show x ∈ perp (a 4) from z)
  exact ⟨_,w.val.1,w.val.2,w.property,h,rfl⟩

theorem anchor_unique (q : s.Six a) {x y z : V} (u : p.Linked x y) (v : q.Linked x z)
    {i j : Fin 6} (ij : j ≠ i) (is : i.val < 3) (js : j.val < 3)
    (m : a i ⬝ᵥ x = 0) (k : a j ⬝ᵥ x = 0) : y = z := by
  rw [← sub_eq_zero]
  refine p.four_zero (i := i) (j := j) (k := 3) (l := 5) ij (by omega) (by omega)
    (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
  · rw [dotProduct_sub,p.link_values u _ (by omega),q.link_values v _ (by omega),
      m,mul_zero,mul_zero,sub_self]
  · rw [dotProduct_sub,p.link_values u _ (by omega),q.link_values v _ (by omega),
      k,mul_zero,mul_zero,sub_self]
  · rw [dotProduct_sub,(p.link_anchors u).2.2,(q.link_anchors v).2.2,sub_self]
  · rw [dotProduct_sub,(p.link_anchors u).2.1,(q.link_anchors v).2.1,sub_self]

end Rank41.Radial.Six

#print axioms Rank41.Radial.Six.anchor_unique

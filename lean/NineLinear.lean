import NineFormula

/-! # The three-dimensional space of first translates -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


namespace Model
variable (m : Model t)

def linear : V →ₗ[ℂ] X := m.T.flip m.z

theorem linear_at (c : V) : m.linear c = m.T c m.z := rfl

theorem red_range : LinearMap.range m.reduction = faces t := by
  rw [reduction,LinearMap.range_comp,m.sur]
  rfl

theorem linear_eq (d : Section r s t) (k : RegularAt r.F r.y) :
    LinearMap.range m.linear = LinearMap.ker m.reduction := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨c,rfl⟩
    rw [LinearMap.mem_ker,m.linear_at,m.reduce_shift,m.zero]
    rfl
  obtain ⟨T,h,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show rim t ≠ ⊥ by intro z;have a := d.rim_dim;rw [z,finrank_bot] at a;contradiction)
  obtain ⟨x,e⟩ := m.sur.ge h.1
  let R := m.reduction.comp (m.link x)
  have f : LinearMap.range T ≤ (LinearMap.range m.linear).map R := by
    rintro _ ⟨v,rfl⟩
    refine ⟨_,⟨v,rfl⟩,?_⟩
    change m.reduction (m.link x (m.linear v)) = T v
    rw [m.linear_at,m.pass,m.link_at,m.reduce_shift,e]
  have j : 2 ≤ finrank ℂ ((LinearMap.range m.linear).map R) :=
    (d.rim_rank h n).trans (Submodule.finrank_mono f)
  have u := positive_sub (show LinearMap.range m.linear ⊓ LinearMap.ker R ≠ ⊥ by
    intro a
    have p : m.z ∈ LinearMap.range m.linear ⊓ LinearMap.ker R := by
      refine ⟨⟨r.y,m.unit _⟩,?_⟩
      change m.reduction (m.link x m.z) = 0
      rw [m.link_at,reduction,LinearMap.comp_apply,e]
      exact h.2
    rw [a,Submodule.mem_bot] at p
    exact m.nz p)
  have j' := balance (LinearMap.range m.linear) R
  have l := balance ⊤ m.reduction
  rw [Submodule.map_top,top_inf_eq,finrank_top,m.red_range,d.face_dim k,dimX] at l
  omega

def equations (e : Eligible (entries r.A) (entries r.N)) :
    Cyclic.Equations r m.toMotion.dual m.toMotion where
  cov := t.cov
  full := Seven.full_column e
  response := m.response
  channel := m.channel
  central i k l := m.channel_shift i (Seven.axis k) l
  linear k := m.response_shift (Seven.axis k)
  formula := m.formula

theorem response_bound (e : Eligible (entries r.A) (entries r.N)) :
    finrank ℂ ((LinearMap.ker m.evaluation).map m.response) ≤ 7 :=
  (m.equations e).upper.trans dimX.le

end Model

end Rank41.Nine

#print axioms Rank41.Nine.Model.linear_eq
#print axioms Rank41.Nine.Model.response_bound

import BoundSixteen
import LockedRows

/-! # The two generic orientations and their numerical restrictions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


open CoefficientRankSum RectangularCompletion
open scoped Matrix.Norms.Elementwise

structure Selected : Prop extends r.Rich where
  fixed : Outside (fixedWalls r.F) r.y
  generic : Cub.Generic r.F r.y

theorem selected_twins {κ : Type} [Finite κ]
    (P : Square ℂ (Fin 40) → V → Prop) (pP : ∀ F, Selectable (P F))
    (L : Square ℂ (Fin 40) → κ → Submodule ℂ V)
    (F : Square ℂ (Fin 40)) (h : Correct F) :
    ∃ r s : Radial 40, r.Twin s ∧ r.Selected ∧ s.Selected ∧ r.BroadColumns ∧
      P r.F r.y ∧ P s.F s.y ∧ Outside (L r.F) r.y ∧ Outside (L s.F) s.y := by
  obtain ⟨r,s,m,b,c,f,⟨x,q⟩,⟨y,t⟩,j,k⟩ :=
    rich_twins (fun F v => Cub.Generic F v ∧ P F v) (fun F => (Cub.selectable F).and (pP F))
      (fun F => Sum.elim (fixedWalls F) (L F)) F h
  exact ⟨r,s,m,⟨b,fun i => j (.inl i),x⟩,⟨c,fun i => k (.inl i),y⟩,f,q,t,
    fun i => j (.inr i),fun i => k (.inr i)⟩

structure Limits (broad : Prop) (e h f j c g d a : ℕ) : Prop where
  dh : h ≤ 4
  dj : j ≤ 10
  da : a + j = 22
  dc : c + 2 = f
  de : h + d = e
  pv : e + 2*d ≤ j
  pin : f ≤ 3*h
  dg : 8 + e ≤ j + g
  half : g ≤ 2*c
  tight : h < e → h + 3 ≤ j
  sat : j ≤ e + 2*d → f ≤ 3*d
  narrow : j ≤ e + 2*d → broad → h ≤ d
  noblock : e ≤ h → 2 ≤ h → f < 3*h
  three : e = 3 → h = 3 → j ≤ 5 → f ≤ 6
  four : e = 4 → h = 4 → j ≤ 6 → ¬broad ∧ f ≤ 6
  six : a = 16 → f ≤ 2*e ∨ f ≤ e + 2
  few : a ≤ 15 → 0 < e → f + 2 ≤ 2*e
  small : 9 ≤ j → f ≤ e + 1

theorem Selected.limits {r : Radial 40} (o : r.Selected) :
    Limits r.BroadColumns (finrank ℂ r.E) (finrank ℂ r.H) (finrank ℂ r.pairSpace)
      (finrank ℂ r.J) (finrank ℂ r.Q) (finrank ℂ r.G) (finrank ℂ r.W)
      (finrank ℂ r.simult) := by
  have k := o.two
  have t := o.strong.cov
  exact ⟨r.H.finrank_le.trans dimV.le,by have := r.dimJ; omega,
    by have := r.dim_simult; omega,by have := r.quotient_dim; omega,r.dimW,r.vertical_estimate t,
    r.dim_pair_le,r.dim_G,r.double_bound o.strong,r.tight_vertical t,
    fun j => Saturated.small ⟨t,j⟩ o.fixed,fun j => Saturated.narrow ⟨t,j⟩ o.fixed,
    fun h => r.no_block o.read (r.graph_if_equal h),o.toRich.three,o.toRich.four,
    r.bound_sixteen o.toRich o.generic,r.pair_bound15 o.reg t (by decide),
    fun j => r.moving_cut t (by omega)⟩

namespace Limits
variable {b : Prop} {e h f j c g d a : ℕ} (l : Limits b e h f j c g d a)
include l

theorem high (k : 16 ≤ a) : f ≤ 6 ∧ c ≤ 4 ∧ c < g := by
  obtain ⟨u,v,w,x,y,z,m,n,o,p,q,_,s,t,i,j',_,_⟩ := l
  omega

theorem front (x : b) (k : 16 ≤ a) :
    2 ≤ e ∧ e ≤ 3 ∧ 4 ≤ f ∧ f ≤ 6 ∧
    (3*g ≥ 4*c+3 ∨ (f = 6 ∧ e = 3 ∧
      ((a = 17 ∧ g = 6 ∧ h = 3) ∨ (a = 16 ∧ 5 ≤ g ∧ 2 ≤ h)))) := by
  have t := l.high k
  obtain ⟨dh,dj,da,dc,de,pv,pin,dg,half,tight,sat,nar,nb,th,fo,six,_,_⟩ := l
  have m (i : j ≤ e + 2*d) := nar i x
  have p (u : e = 4) (v : h = 4) (w : j ≤ 6) := (fo u v w).1 x
  have el : e ≤ 3 := by
    by_contra! w
    by_cases hh : h = 4
    · exact p (by omega) hh (by omega)
    · have := m (by omega)
      omega
  omega

end Limits

end Rank41.Radial

#print axioms Rank41.Radial.selected_twins
#print axioms Rank41.Radial.Selected.limits
#print axioms Rank41.Radial.Limits.high
#print axioms Rank41.Radial.Limits.front

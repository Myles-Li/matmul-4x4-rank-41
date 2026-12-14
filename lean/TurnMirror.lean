import TurnBasis

/-! # Moving a flag while retaining both projections -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


variable {r s u : Radial 40}

theorem Mirror.rebuild (m : r.Mirror s) (g : s.Selected) {t : ℂ}
    (h : r.Turn u t) (gu : u.Selected) (a : s.Accept u.x) :
    ∃ v, u.Mirror v ∧ v.Selected ∧ v.F = s.F ∧ v.i = s.i ∧ v.j = s.j := by
  have c : Chart u.A u.N u.x u.y :=
    ⟨u.g.ax,u.g.nx,⟨_,_,u.g.ad,u.g.nd,u.g.ae,u.g.ne⟩,gu.strong.row⟩
  have l : s.F = reflect u.F := h.F.symm ▸ m.flip
  have i : s.i = u.i := m.fi.trans h.i.symm
  have j : s.j = u.j := m.fj.trans h.j.symm
  have d : Chart s.A s.N u.y u.x := by rw [A,N,l,i,j]; exact c.flip
  have z : zeros s.F (vecMulVec u.y u.x) = s.I := by
    rw [m.silent_eq,← h.I]
    ext k
    rw [mem_zeros,mem_zeros,l]
    change u.F.left k (trMat _) = 0 ↔ _
    rw [tr_outer]
  obtain ⟨d',e',c',f⟩ := d.frame
  have gp : GeneralPoint s.F s.i s.j u.y u.x d' e' c' := by
    refine ⟨f,a.det,?_⟩
    intro _ _ b e k p
    exact g.strong.cov _ b e k (s.silent k (by rw [← z]; exact (mem_zeros _ _).mpr p))
  obtain ⟨p,q,b⟩ := Pure.choose f
  obtain ⟨w,hw⟩ := normalized_dot f.right_ne
  let v : Radial 40 := ⟨s.F,s.correct,s.i,s.j,u.y,u.x,d',e',c',gp,p,q,b,w,hw,
    active_output s.correct gp d.row⟩
  have o : v.Selected := g.move_to rfl rfl rfl a d.row z
  exact ⟨v,⟨gu.strong,o.strong,l,i,j,rfl,rfl⟩,o,rfl,rfl,rfl⟩

theorem Mirror.turn (m : r.Mirror s) (a : r.Selected) (b : s.Selected) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∃ u v, r.Turn u t ∧ u.Mirror v ∧ u.Selected ∧ v.Selected ∧
      v.F = s.F ∧ v.i = s.i ∧ v.j = s.j := by
  filter_upwards [r.turn_available a,b.accept r.p] with t h k
  obtain ⟨u,p,g⟩ := h
  obtain ⟨v,hv,o,q⟩ := m.rebuild b p g (by rw [p.x,← m.sy]; exact k)
  exact ⟨u,v,p,hv,g,o,q⟩

end Rank41.Radial

#print axioms Rank41.Radial.Mirror.rebuild
#print axioms Rank41.Radial.Mirror.turn

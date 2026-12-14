import CommonImage
import TurnRows

/-! # A complete block cannot persist in a radial family -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


theorem proper_block (c : r.Covered) (o : r.OpenReads) (high : 2 ≤ finrank ℂ r.H)
    (peak : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ u, r.Turn u t ∧ finrank ℂ u.H ≤ finrank ℂ r.H) :
    finrank ℂ r.pairSpace < 3 * finrank ℂ r.H := by
  by_contra! full
  by_cases e : finrank ℂ r.E ≤ finrank ℂ r.H
  · exact (r.no_block o (r.graph_if_equal e) high).not_ge full
  obtain ⟨w,hw,nw⟩ := r.vert_nonzero (not_le.mp e)
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show perp r.y ≠ ⊥ by
      intro h
      have v := perp_dim r.g.toFrame.right_ne
      rw [h,finrank_bot] at v
      contradiction)
  have m : vecMulVec z w ∈ stationary r.pairSpace r.mate := by
    change ∀ᶠ t in 𝓝[≠] (0 : ℂ), vecMulVec z w ∈ LinearMap.range (movable r.pairSpace r.mate t)
    have a : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds peak,a] with t pt nt
    obtain ⟨u,k,h⟩ := pt
    have uw : w ∈ u.H := by
      apply (u.H.smul_mem_iff nt).mp
      apply (u.H_mem _).mpr
      exact ⟨w,by simpa only [zero_add] using k.rows c hw⟩
    have b := u.block_mem ((Nat.mul_le_mul_left 3 h).trans (full.trans_eq k.f_eq)) (z := z)
      (by rw [k.y]; exact hz) ⟨w,uw⟩
    obtain ⟨D,kD⟩ := (u.pair_mem _).mp b
    let B : r.pairSpace := ⟨vecMulVec z w - t • D,(r.pair_mem _).mpr ⟨_,k.backward kD⟩⟩
    have be : r.mate B = D := r.xinj ((r.mate_eq B).trans (k.backward kD).symm)
    exact ⟨B,show vecMulVec z w - t • D + t • r.mate B = _ by rw [be,sub_add_cancel]⟩
  rw [r.stays_zero,Submodule.mem_bot] at m
  exact vecMulVec_ne_zero nz nw m

/-- Maximise the projected row dimension without changing the choice of y. -/
theorem select_proper (r : Radial 40) (g : r.Selected) :
    ∃ u : Radial 40, u.Selected ∧ u.F = r.F ∧ u.i = r.i ∧ u.j = r.j ∧ u.y = r.y ∧
      finrank ℂ u.simult = finrank ℂ r.simult ∧ finrank ℂ u.pairSpace = finrank ℂ r.pairSpace ∧
      (2 ≤ finrank ℂ u.H → finrank ℂ u.pairSpace < 3 * finrank ℂ u.H) := by
  let D : Set (Radial 40) := {u | u.Selected ∧ u.F = r.F ∧ u.i = r.i ∧ u.j = r.j ∧
    u.y = r.y ∧ finrank ℂ u.simult = finrank ℂ r.simult ∧ finrank ℂ u.pairSpace = finrank ℂ r.pairSpace}
  let v (u : Radial 40) : Fin 5 := ⟨_,Nat.lt_succ_of_le (u.H.finrank_le.trans dimV.le)⟩
  have mem : r ∈ D := ⟨g,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨_,⟨u,h,rfl⟩,mx⟩ := Set.Finite.exists_maximal (Set.toFinite (v '' D)) ⟨_,r,mem,rfl⟩
  obtain ⟨p,f,i,j,y,a,b⟩ := h
  refine ⟨u,p,f,i,j,y,a,b,fun high => u.proper_block p.strong.cov p.read high ?_⟩
  filter_upwards [u.turn_available p] with t l
  obtain ⟨w,k,o⟩ := l
  have m : w ∈ D := ⟨o,k.F.trans f,k.i.trans i,k.j.trans j,k.y.trans y,k.s_eq.symm.trans a,
    k.f_eq.symm.trans b⟩
  exact ⟨w,k,le_of_not_gt fun bad => (not_le.mpr bad) (mx ⟨_,m,rfl⟩ bad.le)⟩

end Rank41.Radial

#print axioms Rank41.Radial.proper_block
#print axioms Rank41.Radial.select_proper

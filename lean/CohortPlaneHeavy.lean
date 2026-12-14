import CohortPlaneDirection

/-! # The support of a regular word imposes the plane constraints -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


variable {d : Chart t} {Z : Tensor 40} {s : Finset (Fin 40)}

theorem Shares.right (a : Shares r Z s) {M : firstSlot r} (v : M ∈ zeroRows r Z) :
    blocks r.F M.val Z ∈ freeInputs r.F sᶜ := by
  intro i k
  have l := Finset.mem_compl.mp k
  have h : i ∉ r.I := fun m => l (a.anchors m)
  have u : ¬(i = r.i ∨ i = r.j) := fun p => h (r.ij_subset (by simpa using p))
  obtain ⟨w,p,q⟩ := a.word
  have e := congrFun (word_eq M.property p (zeroRows_iff.mp v)) i
  change r.F.left i M.val * w i = ev _ _ _ _ i at e
  rw [ev,if_neg u,not_not.mp (mt (q i h).mp l),mul_zero] at e
  exact e.symm

theorem Shares.left (a : Shares r Z s) {M : firstSlot r} (v : M ∈ zeroRows r Z)
    (z : blocks r.F M.val Z = 0) (cov : r.Covered) : M.val ∈ firstZero r.F s := by
  intro i k
  by_cases l : i ∈ r.I
  · have u := first_iff.mp M.property
    exact cov _ u.1 u.2 i (r.silent i l)
  obtain ⟨w,p,q⟩ := a.word
  have e := word_eq M.property p (zeroRows_iff.mp v)
  rw [z,map_zero] at e
  exact (mul_eq_zero.mp (show r.F.left i M.val * w i = 0 from congrFun e i)).resolve_right
    ((q i l).mpr k)

theorem Chart.Regular.heavy (p : d.Regular Z) (a : Shares r Z s) : Heavy r.F s d.direction := by
  let L := (blockMap r Z).domRestrict (firstSlot r)
  have x := Twv.balance (zeroRows r Z) L
  rw [p.six] at x
  have l : (zeroRows r Z ⊓ LinearMap.ker L).map (firstSlot r).subtype ≤
      quiet r.F s d.direction := by
    rintro _ ⟨M,⟨k,z⟩,rfl⟩
    exact ⟨a.left k z t.cov,p.on_plane k⟩
  have b := Submodule.finrank_mono l
  rw [Submodule.finrank_map_subtype_eq] at b
  have c : finrank ℂ ((zeroRows r Z).map L) ≤ 2 := p.two_blocks
  refine ⟨d.dim_direction.trans p.plane,le_trans (by omega) b,fun h => ?_⟩
  have k : (zeroRows r Z).map L = ⊥ := by
    apply bot_unique
    rintro _ ⟨M,u,rfl⟩
    exact h.le (a.right u)
  rw [k,finrank_bot] at x
  exact le_trans (by omega) b

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Regular.heavy

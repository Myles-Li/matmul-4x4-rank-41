import ExtraDirection

/-! # All physical inputs on a singular support share one column -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


open Motion

variable {b c : V} {W C : r.pairSpace}

theorem same_dark (W : r.pairSpace) {i} (hi : i ∈ r.darkLive W.val) :
    r.F.right i (r.mate W) = 0 := by
  have k := congrFun (r.mate_eq W) i
  rw [send_apply,send_apply,hi.1,mul_zero] at k
  exact (mul_eq_zero.mp k).resolve_left (r.active_nonzero _ hi.2)

theorem shared_line (g : r.Covered) (nb : FreeRow r.y b)
    (nc : normalPair r.y b c) (pr : r.preserve b c)
    (nw : W ≠ 0) (bad : ¬ Function.Injective (r.shot b W)) :
    ∃ z : perp r.y, z ≠ 0 ∧ b ⬝ᵥ z.val = 0 ∧ c ⬝ᵥ z.val = 0 ∧
      (∀ x ∈ r.allBlind (r.darkLive W.val), x.val ∈ ray z.val) ∧
      ∀ B : r.pairSpace, r.darkLive W.val ⊆ r.darkLive B.val →
        ∃ u v : V, B.val = vecMulVec z.val u ∧ r.mate B = vecMulVec z.val v ∧ u ∈ r.slots z := by
  have t := r.bad_mask g nb nw bad
  have n : r.allBlind (r.darkLive W.val) ≠ ⊥ := by
    intro e
    apply nw
    apply Subtype.ext
    apply Matrix.mulVec_injective
    funext v
    have h := r.live_column (W := W) (r.pair_le W.property) v (fun _ m => m.1)
    rw [e,Submodule.mem_bot] at h
    rw [Submodule.coe_zero,zero_mulVec]
    exact congrArg Subtype.val h
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  have k := pr _ t
  have l (x) (hx : x ∈ r.allBlind (r.darkLive W.val)) : x.val ∈ ray z.val := by
    obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp
      (common_column r.g.toFrame.right_ne nb nc nz (t z hz) (k z hz) (t x hx) (k x hx))
    exact Submodule.mem_span_singleton.mpr ⟨a,congrArg Subtype.val e⟩
  refine ⟨z,nz,t _ hz,k _ hz,l,?_⟩
  intro B m
  have h := r.pair_rows (r.mate_eq B)
  obtain ⟨u,a⟩ := Extn.single_column r nz (fun v =>
    l _ (r.live_column (W := W) h.1 v (fun i hi => (m hi).1)))
  obtain ⟨v,e⟩ := Extn.single_column r nz (fun v =>
    l _ (r.live_column (W := W) h.2 v (fun i hi => r.same_dark B (m hi))))
  refine ⟨u,v,a,e,v,?_⟩
  rw [Aligned,← e,← a,r.mate_eq]

theorem small_ground (o : r.Regular) {z : perp r.y} (nz : z ≠ 0) {u : V} (nu : u ≠ 0)
    (e : W.val = vecMulVec z.val u) (h : u ∈ r.slots z)
    (l : ∀ x ∈ r.allBlind (r.darkLive W.val), x.val ∈ ray z.val) :
    finrank ℂ (ground r.F (r.missing z u)) = 2 := by
  let s := r.missing z u
  have m : ground r.F s ⊓ perp r.y ≤ ray z.val := by
    intro x hx
    apply l ⟨x,hx.2⟩
    intro M hM
    have a (i) (hi : i ∉ s) : r.F.left i M = 0 := by
      apply hM
      exact fun p => hi ((r.missing_iff i).mpr (by rw [← e]; exact p))
    exact (Restriction.off_iff _ _).mp (kill_ground _ _ r.correct a) x hx.1
  obtain ⟨v,hv⟩ := r.slotmem.mp h
  have j := r.two_in_fiber nz nu hv
  have zv : z.val ≠ 0 := fun e => nz (Subtype.ext e)
  obtain ⟨w,nw,g⟩ := second_fiber o s zv
  have hz := has_column (Nat.lt_of_lt_of_le (by decide : 0 < 2) j)
  have hw := has_column (Nat.lt_of_lt_of_le (by decide : 0 < 2) (j.trans g))
  obtain ⟨p,k⟩ := two_carrier hz hw zv (not_ray z.property nw)
  have a := off_dim (ground r.F s) r.y r.g.toFrame.right_ne
  have b := (Submodule.finrank_mono m).trans (dim_ray _)
  exact le_antisymm (a.trans (Nat.add_le_add_right b 1)) (p.ge.trans (Submodule.finrank_mono k))

end Rank41.Radial

#print axioms Rank41.Radial.shared_line
#print axioms Rank41.Radial.small_ground

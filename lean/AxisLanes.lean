import AxisLine

/-! # Rows carried by every column of a plane -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


def TwoAt (s : Radial n) := ∀ a, 2 ≤ finrank ℂ (s.rowPairAt (r.axis a))

theorem trans_le {s : Radial n} {z w : V} : r.transmitting s z w ≤ s.rowPairAt z :=
  inf_le_left

theorem ManyRows.two_at {r s : Radial n} (m : r.Mirror s) (h : r.ManyRows) : r.TwoAt s := by
  intro a
  obtain ⟨u,v,d⟩ := m.front.row
  obtain ⟨w,e⟩ := d.onto (-a,1)
  exact (r.transmit_two m (t := a) (w := w) (congrArg Prod.fst e) (congrArg Prod.snd e) h).trans
    (Submodule.finrank_mono r.trans_le)

theorem share_axes {u s : Radial n} (a : r.TwoAt s) (b : u.TwoAt s)
    (k : ¬ u.axisPlane ≤ r.axisPlane) (small : finrank ℂ s.pairSpace ≤ 6) :
    ∃ D : Submodule ℂ (V × V), finrank ℂ D = 2 ∧
      (∀ z ∈ u.axisPlane, D ≤ s.rowPairAt z) ∧
      (∀ z ∈ r.axisPlane, z ≠ 0 → finrank ℂ (s.rowPairAt z) ≤ 2) := by
  obtain ⟨y,hy,ny⟩ := SetLike.not_le_iff_exists.mp k
  obtain ⟨p,hp,o⟩ := separate_vec ny
  have off (z) (hz : z ∈ r.axisPlane) : p ⬝ᵥ z = 0 := (dotProduct_comm _ _).trans (o z hz)
  have g : ¬ u.axisPlane ≤ perp p := fun l => hp ((dotProduct_comm y p).trans (l hy))
  obtain ⟨c,d,ne,pc,pd⟩ := u.axis_choice g
  let D := LinearMap.range (s.visit p)
  have top : rk (s.visit p) ≤ 2 := by
    have j := s.lane_bound (r.axis_ne _) (r.axis_independent one_ne_zero)
      (off _ (r.in_axes _)) (off _ (r.in_axes _))
    exact (show ∀ l m n f : ℕ, l+(m+n) ≤ f → 2 ≤ m → 2 ≤ n → f ≤ 6 → l ≤ 2 by
      intros; omega) _ _ _ _ j (a _) (a _) small
  have hi : 2 ≤ rk (s.visit p) := (b c).trans (Submodule.finrank_mono (s.rowPair_le pc))
  have eq (t : ℂ) (p₀ : p ⬝ᵥ u.axis t ≠ 0) : s.rowPairAt (u.axis t) = D :=
    Submodule.eq_of_le_of_finrank_le (s.rowPair_le p₀) (top.trans (b t))
  refine ⟨D,le_antisymm top hi,?_,?_⟩
  · intro z hz l hl
    apply s.laneColumns_iff.mp
    have j : u.axisPlane ≤ s.laneColumns l := u.axes_generated ne
      (s.laneColumns_iff.mpr ((eq c pc).ge hl)) (s.laneColumns_iff.mpr ((eq d pd).ge hl))
    exact j hz
  intro z hz nz
  have pt : ¬r.axisPlane ≤ ray z := by
    intro l
    have q := (Submodule.finrank_mono l).trans (dim_ray _)
    rw [axes_dim] at q
    contradiction
  obtain ⟨t,nt⟩ := (r.escape_axis pt).exists
  have f := s.lane_bound nz nt (off _ hz) (off _ (r.in_axes t))
  exact (show ∀ l m n f : ℕ, l+(m+n) ≤ f → 2 ≤ l → 2 ≤ n → f ≤ 6 → m ≤ 2 by
    intros; omega) _ _ _ _ f hi (a t) small

theorem axes_match {s u : Radial n} (o : s.OpenReads)
    (x : r.x = s.y) (v : u.x = s.y) (a : r.TwoAt s) (b : u.TwoAt s)
    (small : finrank ℂ s.pairSpace ≤ 6) : r.axisPlane = u.axisPlane := by
  by_contra ne
  have h : ¬r.axisPlane ≤ u.axisPlane := fun k =>
    ne (Submodule.eq_of_le_of_finrank_le k (by rw [axes_dim,axes_dim]))
  have k : ¬u.axisPlane ≤ r.axisPlane := fun j =>
    ne (Submodule.eq_of_le_of_finrank_le j (by rw [axes_dim,axes_dim])).symm
  have l : r.axisPlane ⊔ u.axisPlane ≤ perp s.y :=
    sup_le (by rw [← x]; exact r.axes_off) (by rw [← v]; exact u.axes_off)
  have z : r.axisPlane ⊔ u.axisPlane = perp s.y := by
    apply Submodule.eq_of_le_of_finrank_le l
    have d := Submodule.finrank_lt_finrank_of_lt (show r.axisPlane < r.axisPlane ⊔ u.axisPlane
      from lt_of_le_of_ne le_sup_left (fun e => k (sup_eq_left.mp e.symm)))
    rw [axes_dim] at d
    rw [perp_dim s.g.toFrame.right_ne]
    exact d
  have e := Submodule.finrank_sup_add_finrank_inf_eq r.axisPlane u.axisPlane
  rw [z,perp_dim s.g.toFrame.right_ne,axes_dim,axes_dim] at e
  obtain ⟨w,⟨m,t⟩,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show r.axisPlane ⊓ u.axisPlane ≠ ⊥ by intro j; rw [j,finrank_bot] at e; contradiction)
  obtain ⟨D,d,hd,c⟩ := r.share_axes a b k small
  obtain ⟨G,g,hg,_⟩ := u.share_axes b a h small
  have dg : D = G := (Submodule.eq_of_le_of_finrank_le (hd _ t) ((c _ m nw).trans d.ge)).trans
    (Submodule.eq_of_le_of_finrank_le (hg _ m) ((c _ m nw).trans g.ge)).symm
  apply s.no_wide_lanes o d.ge
  intro y hy p hp
  apply s.laneColumns_iff.mp
  rw [← z] at hy
  exact (show r.axisPlane ⊔ u.axisPlane ≤ s.laneColumns p from sup_le
    (fun w a => s.laneColumns_iff.mpr (hg w a (dg ▸ hp)))
    (fun w a => s.laneColumns_iff.mpr (hd w a hp))) hy

end Rank41.Radial

#print axioms Rank41.Radial.share_axes
#print axioms Rank41.Radial.axes_match

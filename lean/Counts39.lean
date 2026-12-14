import MirrorLimit
import Lower39
import GraphSix
import NoBlock
import SixteenBound
import SmoothTwins
import ReverseRows

/-! # Necessary inequalities at length thirty-nine -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


structure RegularData : Prop where
  strong : r.Strong
  read : r.OpenReads
  reg : r.Regular
  smooth : Smooth r.F r.y

abbrev regularSets (F : Square ℂ (Fin n)) :=
  Sum.elim (readImages F) (walls F)

theorem good_twins (F : Square ℂ (Fin n)) (h : Correct F) (size : n ≤ 40) :
    ∃ r s : Radial n, r.Twin s ∧ r.RegularData ∧ s.RegularData ∧
      cols (entries r.A) ⊔ cols (entries r.N) = ⊤ ∧ Eligible (entries r.A) (entries r.N) := by
  obtain ⟨r,s,m,p,q,f,a,b,c⟩ := smooth_twins regularSets F h size
  exact ⟨r,s,m,⟨m.front,fun i => p (.inl i),fun i => p (.inr i),b⟩,
    ⟨m.back,fun i => q (.inl i),fun i => q (.inr i),c⟩,f,a⟩

theorem slight (r : Radial 39) (h : r.RegularData)
    (p : 0 < finrank ℂ r.E) (b : 2*finrank ℂ r.E ≤ finrank ℂ r.pairSpace) :
    16 ≤ finrank ℂ r.simult := by
  rcases r.regular_pair h.reg h.strong.cov (by decide) (r.plane_pair p b) with l | l
  · exact l
  · have := l.1; omega

set_option maxHeartbeats 1600000 in
theorem counts39 (r : Radial 39) (o : r.RegularData) :
    finrank ℂ r.simult ≤ 16 ∧ finrank ℂ r.Q ≤ 4 ∧ finrank ℂ r.Q < finrank ℂ r.G ∧
    (3 * finrank ℂ r.G ≤ 4 * finrank ℂ r.Q + 4 → finrank ℂ r.simult ≤ 15) := by
  have g := o.strong
  have s := r.size
  have a := r.dim_pair_le
  have b := r.dimJ
  have c := r.dim_G
  have d := r.quotient_dim
  have e := r.double_bound g
  have f := r.dimW
  have k := r.vertical_estimate g.cov
  have h : finrank ℂ r.H ≤ 4 := r.H.finrank_le.trans dimV.le
  have p := r.all_cut
  have q := r.plane_cut
  have l := r.tight_vertical g.cov
  have t := r.tight_at_four g
  have i := r.moving_cut g.cov
  have u := r.four_cut g (by decide)
  have v (e : finrank ℂ r.E ≤ finrank ℂ r.H) := r.graph_cap (r.graph_if_equal e)
  have nb (e : finrank ℂ r.E ≤ finrank ℂ r.H) := r.no_block o.read (r.graph_if_equal e)
  have sl := r.slight o
  have sd := r.dim_simult
  have st := r.sixteen_limit g.cov
  have gr := r.graph_six g o.smooth
  omega

end Rank41.Radial

#print axioms Rank41.Radial.good_twins
#print axioms Rank41.Radial.counts39

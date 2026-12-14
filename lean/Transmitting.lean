import ColumnRows

/-! # The rows transferring both the radial and mixed motions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


def physOn (z : V) (M : Mat4) : Submodule ℂ (V × V) :=
  (LinearMap.range (send r.F r.X)).comap
    ((send r.F M).comp ((rowOuter z).comp (LinearMap.fst ℂ V V)))

def transmitting (s : Radial n) (z w : V) :=
  s.rowPairAt z ⊓ (s.physOn z (trMat r.P) ⊓ s.physOn z (trMat (r.dir w)))

theorem lost_transmits {s : Radial n} (m : r.Mirror s) {t : ℂ}
    {w : V} (a : r.score w = -t) (b : r.scoreN w = 1) {f} (l : r.Lost s.p w f) :
    ∃ u ∈ (r.transmitting s (r.axis t) w).map (LinearMap.fst ℂ V V),
      ∀ y z : V, f (r.imageJ.mkQ (y,z)) = (y + t • z) ⬝ᵥ u := by
  obtain ⟨u,⟨v,k⟩,_,e⟩ := r.lost_row m a b l
  obtain ⟨p,_,q⟩ := r.vanishings l (r.watch_pair e)
  obtain ⟨C,hC⟩ := r.transfer_exists p
  obtain ⟨D,hD⟩ := r.transfer_exists q
  exact ⟨_,⟨(u,v),⟨k,⟨_,r.transfer_word m hC (r.g.pure_respects r.pure)⟩,
    ⟨_,r.transfer_word m hD (r.dir_kept w)⟩⟩,rfl⟩,e⟩

theorem transmitting_count {s : Radial n} (m : r.Mirror s) {t : ℂ}
    {w : V} (a : r.score w = -t) (b : r.scoreN w = 1) :
    finrank ℂ r.G ≤ finrank ℂ (LinearMap.range (r.watchMove s.p)) +
      finrank ℂ (LinearMap.range ((r.shadowQ s.p).comp (r.watchMove w))) +
        finrank ℂ ((r.transmitting s (r.axis t) w).map (LinearMap.fst ℂ V V)) := by
  let R := LinearMap.range (r.watchMove s.p)
  let L := (r.shadowQ s.p).comp (r.watchMove w)
  let T := LinearMap.range L
  let D := T.mkQ.comp (R.mkQ.comp r.imageJ.mkQ)
  have onto : Function.Surjective D := T.mkQ_surjective.comp
    (R.mkQ_surjective.comp r.imageJ.mkQ_surjective)
  have low : finrank ℂ ((r.G ⧸ R) ⧸ T) ≤ finrank ℂ ((r.transmitting s (r.axis t) w).map (LinearMap.fst ℂ V V)) := by
    apply rowTest_bound _ t D onto
    intro y z p
    apply (Submodule.Quotient.mk_eq_zero T).mpr
    by_contra bad
    obtain ⟨f,hf,k⟩ := Submodule.exists_le_ker_of_notMem bad
    have l : r.Lost s.p w (f.comp R.mkQ) := by
      refine ⟨fun e => hf (LinearMap.congr_fun e (r.imageJ.mkQ (y,z))),?_,fun u => k ⟨u,rfl⟩⟩
      intro u
      rw [LinearMap.comp_apply,show R.mkQ (r.watchMove s.p u) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨u,rfl⟩,map_zero]
    obtain ⟨u,hu,e⟩ := r.lost_transmits m a b l
    exact hf ((e y z).trans (p u hu))
  have i := R.finrank_quotient_add_finrank
  have j := T.finrank_quotient_add_finrank
  exact (show ∀ a b c d e f : ℕ, a + b = c → d + e = a → d ≤ f → c ≤ b + e + f by
    intros; omega) _ _ _ _ _ _ i j low


theorem transmit_two {s : Radial n} (m : r.Mirror s) {t : ℂ}
    {w : V} (a : r.score w = -t) (b : r.scoreN w = 1)
    (large : 4 * finrank ℂ r.Q + 3 ≤ 3 * finrank ℂ r.G) :
    2 ≤ finrank ℂ (r.transmitting s (r.axis t) w) := by
  have c := r.transmitting_count m a b
  have e := r.twin_size (q := s.p) m.front m.scores
  have d := r.shadow_size (q := s.p) m.scores w
  have k := (r.watchMove s.p).finrank_range_add_finrank_ker
  have h := Submodule.finrank_map_le (LinearMap.fst ℂ V V) (r.transmitting s (r.axis t) w)
  omega

end Rank41.Radial

#print axioms Rank41.Radial.lost_transmits
#print axioms Rank41.Radial.transmit_two

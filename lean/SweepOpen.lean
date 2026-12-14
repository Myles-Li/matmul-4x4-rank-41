import SweepNear

/-! # Nearby hyperplanes have the same lower ranks -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


open Filter Topology

namespace Chart

structure Good (b : V) : Prop where
  nz : b ≠ 0
  detects : d.Detect b
  full : 2 ≤ rk (d.radial b)
  local_rank : ∀ x, d.family x b = 0 → x ≠ 0 → 2 ≤ rk (d.family x)

theorem near (v : V) : ∀ᶠ t in 𝓝 (0 : ℂ), d.Good (step r.y v t) := by
  let H (t : ℂ) (x : TenSpace) := d.family x (step r.y v t) = 0 ∧ rk (d.family x) ≤ 1
  have cl : IsClosed {u : ℂ × TenSpace | H u.1 u.2} :=
    (isClosed_eq (Seven.bilinear_cont d.family continuous_snd ((cont_step r.y v).comp continuous_fst))
      continuous_const).inter ((Extn.rank_closed d.family 1).preimage continuous_snd)
  have scale (t x) (c : ℂ) (h : H t x) : H t (c • x) := by
    unfold H
    rw [map_smul]
    refine ⟨by rw [LinearMap.smul_apply,h.1,smul_zero],le_trans (rk_mono ?_) h.2⟩
    intro z a
    rw [LinearMap.smul_apply,a,smul_zero]
  have zero (x) (h : H 0 x) : x = 0 := by
    by_contra n
    exact (by decide : ¬ 2 ≤ 1) ((d.origin_rank (by simpa using h.1) n).trans h.2)
  have w : r.y ∈ {b | rk (d.radial b) ≤ 1}ᶜ := by
    change ¬ rk (d.radial r.y) ≤ 1
    rw [d.radial_rank];decide
  have u := (cont_step r.y v).continuousAt (x := 0)
  filter_upwards [Extn.avoid_near H cl scale zero,
    u (((Extn.rank_closed d.radial 1).isOpen_compl).mem_nhds (by rw [step_zero];exact w)),
    u.eventually_ne (by rw [step_zero];exact r.g.toFrame.right_ne),d.detect_near v] with t a b n e
  refine ⟨n,e,Nat.lt_of_not_ge b,?_⟩
  intro x k l
  by_contra! q
  exact l (a x ⟨k,Nat.le_of_lt_succ q⟩)

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.near

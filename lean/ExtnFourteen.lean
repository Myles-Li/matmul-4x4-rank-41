import ExtnProjected
import ExtnIndependent

/-! # Excluding simultaneous dimension fourteen -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence

open Radial Motion Pencil Filter Topology
variable {n : ℕ} {r : Radial n} {b : V}


theorem joint_general {P Q : V → Prop} (p : General P) (q : General Q) :
    General (fun x => P x ∧ Q x) := by
  obtain ⟨u,hu⟩ := p.1
  obtain ⟨v,hv⟩ := q.1
  have k := (inv_injective (G := ℂ)).tendsto_cofinite.eventually (q.2 v hv u)
  obtain ⟨t,a,b,nt⟩ := ((p.2 u hu v).and (k.and (eventually_cofinite_ne 0))).exists
  have e := (mul_left_injective₀ (neg_ne_zero.mpr nt)).tendsto_cofinite.eventually
    (q.2 _ b 0)
  obtain ⟨s,m,n⟩ := ((p.2 _ a 0).and e).exists
  have eq : (s * -t) • (u - t⁻¹ • v) = s • (v - t • u) := by
    rw [mul_smul,neg_smul,smul_sub,smul_inv_smul₀ nt,neg_sub]
  rw [eq] at n
  exact ⟨⟨_,m,n⟩,fun x h z => (p.2 x h.1 z).and (q.2 x h.2 z)⟩

theorem no_fourteen (r : Radial n) (g : r.Strong) (h : r.BroadColumns)
    (np : ¬ r.HasPair) (j : rankChoice r.F r.y)
    (d : finrank ℂ r.simult = 14) (l : finrank ℂ r.E + 2 ≤ finrank ℂ r.pairSpace) :
    False := by
  obtain ⟨P,p,k⟩ := independent_general r g.cov np d l
  have fg : General (Four r) := r.four_general g h
  obtain ⟨Q,q,e⟩ := flexible_general r (joint_general p (joint_general fg (general_peak j)))
  obtain ⟨b,m,bg,mob⟩ := r.normal_choice q
  obtain ⟨⟨a,f,z⟩,u⟩ := e b m
  have mov : r.Moving b := by
    refine ⟨bg.1,mob,?_⟩
    intro B _ nb
    apply (injective_iff_map_eq_zero _).mpr
    intro t t0
    exact r.faithful bg (r.pair_le B.property) (fun h => nb (Subtype.ext h)) t0
  have two : 2 ≤ finrank ℂ (r.onPlane b) := by have := r.dim_onPlane b;omega
  apply exclude_moving ⟨g.cov,bg,k b a,mov,d.le,two⟩ u f
  filter_upwards [(projection_near z).filter_mono (nhdsNE_le_cofinite 0)] with t ht
  exact ((two.trans (initial_pair_count r b)).trans ht).trans (embed_count g.cov)

end Rank41.Extn

#print axioms Rank41.Extn.no_fourteen

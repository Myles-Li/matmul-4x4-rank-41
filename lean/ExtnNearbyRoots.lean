import ExtnNearby

/-! # A square for every nearby large fiber -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence

open Radial Motion Pencil Filter Topology
variable {n : ℕ} {r : Radial n} {b : V}


def EligibleRoot {r : Radial n} {b : V} (v : Witness r b) :=
  finrank ℂ (localRelations (reads r b) v.u) ≤ 2

theorem based_support (a : Good r b) (p : Flexible r b) {u : Words n}
    (s : Based r b (mask {i | u i ≠ 0})) :
    Function.Injective (diagonal (reads r b) u) ∧
    finrank ℂ (localRelations (reads r b) u) ≤ 2 := by
  obtain ⟨w,g,B,h,k,e,⟨q⟩⟩ := s
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply a.moving.inj _ h k
    rw [← e,map_zero]
    funext i
    rw [diagonal_apply,Pi.zero_apply]
    by_cases f : u i = 0
    · rw [g i (fun j => j f),zero_mul]
    rw [(mul_eq_zero.mp (show u i * reads r b i x = 0 from congrFun hx i)).resolve_left f,
      mul_zero]
  refine le_trans (Submodule.finrank_mono ?_) (a.local_size p.1 h k q)
  rintro Q ⟨sym,l⟩
  refine ⟨sym,fun i hi => ?_⟩
  by_cases f : u i = 0
  · have z := g i (fun j => j f)
    have v : r.F.right i B.val ≠ 0 := hi
    have d := congrFun (LinearMap.congr_fun e (Q (reads r b i))) i
    rw [diagonal_apply,z,zero_mul,shot_apply,send_apply] at d
    exact (mul_eq_zero.mp d.symm).resolve_right v
  exact l i f

theorem root_near (a : Good r b) (p : Flexible r b) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), 2 ≤ finrank ℂ (moving r b t) →
      ∃ v : Witness r b, EligibleRoot v ∧ Follows t v := by
  have k := eventually_all.mpr (fun I => based_near a (mask I))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds k,
    eventually_nhdsWithin_of_eventually_nhds (clear_near a p),
    (tilt_onto r b).filter_mono (nhdsNE_le_cofinite 0),
    (channel_small a).filter_mono (nhdsNE_le_cofinite 0)] with t hk c e d
  intro h
  obtain ⟨R,j⟩ := room_for a e d
  obtain ⟨u,nu,⟨q⟩⟩ := find_square (R := R) (X := ↥(moving r b t))
    ((pulseMap r b).domRestrict (moving r b t)) (fun u => j _ u.property)
    (fun u z => Subtype.ext (pulse_faithful a u.property.1 z)) h
  have v : u.val ≠ 0 := fun f => nu (Subtype.ext f)
  have sm : rk (pulse r b u.val) ≤ 1 := by
    have sub : LinearMap.range (pulse r b u.val) ≤ line (pulse r b u.val q.x) := by
      rintro _ ⟨x,rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨q.l x,LinearMap.ext fun y => ?_⟩
      change q.l x • pulse r b u.val q.x y = pulse r b u.val x y
      change SquareOf (pulse r b u.val) at q
      rw [q.eq,q.eq,q.unit,one_smul]
    exact (Submodule.finrank_mono sub).trans (line_le _)
  obtain ⟨inj,low⟩ := based_support a p (u := u.val) (hk _ u.val u.property v sm
    (fun i hi => by_contradiction hi))
  exact ⟨⟨u.val,q,inj,c _ u.property v sm⟩,low,fun x hx => (q.zero_iff _).mp (u.property.2 x hx)⟩

end Rank41.Extn

#print axioms Rank41.Extn.root_near

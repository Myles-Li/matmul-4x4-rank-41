import TwvLocal

/-! # The two rows of the lifted coefficient -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

theorem first (u : r.pairSpace) : t.R r.X u = vecMul t.b u.val := by
  change probe (LinearMap.proj 0) (r.decode r.X (t.lift unit0 u)) = _
  rw [t.lift_eq,map_sub,r.decode_exchange,r.decode_x _ (r.surface_off t.cov _ _),
    r.surface_mul _ _ _ (r.pair_le u.property),r.decode_x _ (fun _ hx => hx),
    vecMulVec_mul,t.phys_off,vecMulVec_zero,sub_zero,probe_outer]
  simp [unit0]

theorem second (u : r.pairSpace) : t.R r.P u = vecMul t.b (r.mate u) := by
  change probe (LinearMap.proj 0) (r.decode r.P (t.lift unit0 u)) = _
  rw [t.lift_eq,map_sub,r.exchange_pair (r.mate_eq u) _ (r.surface_off t.cov _ _),
    r.surface_mul _ _ _ (r.pair_rows (r.mate_eq u)).2,
    r.decode_x _ (r.g.pure_respects r.pure),vecMulVec_mul,t.phys_off,
    vecMulVec_zero,sub_zero,probe_outer]
  simp [unit0]

theorem row_inj : Function.Injective ((t.R r.X).prod (t.R r.P)) := by
  intro u v e
  apply t.ok.1
  apply Subtype.ext
  change (vecMul t.b u.val,vecMul t.b (r.mate u)) =
    (vecMul t.b v.val,vecMul t.b (r.mate v))
  rw [← t.first,← t.first,← t.second,← t.second]
  exact e

theorem row_onto (s v : V) (h : (s,v) ∈ r.E) :
    ∃ u : r.pairSpace, t.R r.X u = s ∧ t.R r.P u = v := by
  obtain ⟨u,hu⟩ := t.ok.2 ⟨(s,v),h⟩
  refine ⟨u,?_⟩
  rw [t.first,t.second]
  exact Prod.mk.inj (congrArg Subtype.val hu)

theorem lift_off (a : V) (u : r.pairSpace) {k : Fin n} (hk : k ∈ r.I) :
    t.lift a u k = 0 := by
  rw [t.lift_eq,Pi.sub_apply,send_apply,send_apply,r.surface_off t.cov _ _ _ (r.silent _ hk),
    r.silent _ hk,zero_mul,zero_mul,sub_zero]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.row_inj
#print axioms Rank41.Twv.Frame.row_onto

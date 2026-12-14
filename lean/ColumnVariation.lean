import NormalSpace

/-! # A physical input on a visible column forbids transverse motion -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


variable {b c : V} {B W : r.pairSpace} {z : perp r.y}

structure AtColumn (b : V) (B : r.pairSpace) (z : perp r.y) : Prop where
  nb : FreeRow r.y b
  bz : b ⬝ᵥ z.val = 0
  seen : r.visible z
  shape : ∃ u v : V, B.val = vecMulVec z.val u ∧ r.mate B = vecMulVec z.val v
  phys : r.family b B = 0
  inj : Function.Injective (r.shot b B)

def Varies (b c : V) (B : r.pairSpace) := ∃ C : r.pairSpace,
  (∀ i, r.F.right i B.val = 0 → r.F.right i C.val = 0) ∧
  r.family c B = r.family b C

theorem vary_cross (g : r.Covered) (h : r.family b B = 0) (m : r.Varies b c B)
    (W : r.pairSpace) : Vary (r.shot b B) (r.shot b W) (r.transRow b c B) := by
  obtain ⟨C,s,e⟩ := m
  have k (u : T) : r.shot b (-C) u + send r.F (r.surface c u.1) B.val ∈ r.realWords := by
    apply (Submodule.Quotient.mk_eq_zero r.realWords).mp
    change r.realWords.mkQ (_ + _) = 0
    rw [map_add,shot_family,map_neg,← e,LinearMap.neg_apply,family_apply,neg_add_cancel]
  have a (i) (m : r.F.right i B.val = 0) : r.F.right i (-C).val = 0 := by
    rw [Submodule.coe_neg,map_neg,s i m,neg_zero]
  intro p q u v j l
  have t := match_decode (C := -C) a j l
  rw [decoded_move g h k,decoded_move g h k,neg_inj] at t
  exact t

theorem radial_transverse (p : r.AtColumn b B z) (cz : c ⬝ᵥ z.val ≠ 0)
    (u : T) (hu : u.1 = 0) (hz : r.transRow b c B u = 0) : u = 0 := by
  obtain ⟨v,w,hv,hw⟩ := p.shape
  have e : r.shot b B u = send r.F r.X (vecMulVec z.val (u.2.1 • v + u.2.2 • w)) := by
    rw [shot_apply,panel_apply,hu,map_zero,zero_add,send_add,send_smul,send_smul,
      ← mate_eq,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,← hv,← hw,map_add,map_smul,map_smul]
  change vecMul c (r.splitWord (r.shot b B u)) = 0 at hz
  rw [e,splitWord_eq,vecMul_vecMulVec] at hz
  apply p.inj
  rw [e,(smul_eq_zero.mp hz).resolve_left cz,vecMulVec_zero,map_zero,map_zero]

theorem transverse_bound (g : r.Covered) (p : r.AtColumn b B z)
    (nc : normalPair r.y b c) (pr : r.preserve b c) (m : r.Varies b c B) :
    finrank ℂ (LinearMap.ker (r.family b)) ≤ 2 := by
  suffices Variation (LinearMap.ker (r.family b)) (r.shots b) B (r.thin b)
      (r.lineWords b c) (r.transRow b c B) from this.two
  refine ⟨r.dim_thin p.nb,r.dim_lineWords p.nb nc,inf_le_left,p.phys,p.inj,
    r.transRow_rank g p.nb nc p.phys p.inj,?_,?_,?_,?_,?_,?_⟩
  · intro u
    exact ⟨fun h => h.2,fun h => ⟨r.physical_thin g p.phys ⟨u,rfl⟩,h⟩⟩
  · intro W _ nw small
    have bad : ¬ Function.Injective (r.shot b W) := by
      intro j
      have a := (Submodule.finrank_mono small).trans (r.dim_lineWords p.nb nc).le
      change finrank ℂ (LinearMap.range (r.shot b W)) ≤ 4 at a
      rw [LinearMap.finrank_range_of_inj j,dimT] at a
      contradiction
    exact r.radial_transverse p (r.transverse_on_visible g p.nb nc pr p.seen p.bz nw bad)
  · exact fun _ h => r.physical_thin g h
  · exact fun W _ => r.vary_cross g p.phys m W
  · exact fun _ _ h => r.radial_inj p.nb h
  · exact fun _ h => r.bad_line g p.nb pr h

end Rank41.Radial

#print axioms Rank41.Radial.transverse_bound

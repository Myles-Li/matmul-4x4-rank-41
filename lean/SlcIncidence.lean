import SlcWords

/-! # The two evaluations of an intrinsic word -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {n : ℕ} (r : Radial n)

abbrev contents := Data r.F r.i r.j
abbrev sys := sections r.F r.i r.j

def make : Words n →ₗ[ℂ] contents r :=
  let L := project r.F r.i r.j
  LinearMap.id.prod ((L.comp (Twv.diag r.F (vecMulVec r.d r.y))).prod
    (L.comp (Twv.diag r.F (vecMulVec r.e r.y))))

theorem make_test (b a : V) (w : Words n) :
    test r.F r.i r.j b a (make r w) =
    project r.F r.i r.j (Twv.diag r.F (r.surface b a) w) := by
  change error r.F r.i r.j (make r w) _ = _
  rw [error_eq,surface_apply,adjust_eq,← act_eq,← act_eq,map_sub,map_sub,map_smul,map_smul,
    map_sub,map_sub,map_smul,map_smul]
  simp only [act_eq]
  rfl

def Fits (b : V) (T : contents r) :=
  active r.i r.j T.1 ∧ (∀ a, test r.F r.i r.j r.y a T = 0) ∧
    ∀ a, test r.F r.i r.j b a T = 0

theorem determined {b : V} {T : contents r} (h : Fits r b T) : make r T.1 = T := by
  have f (a) := h.2.1 a
  have q (a) : project r.F r.i r.j (Twv.diag r.F (vecMulVec a r.y) T.1) =
      r.A (vecMulVec a r.y) • T.2.1 + r.N (vecMulVec a r.y) • T.2.2 := by
    have e : error r.F r.i r.j T (vecMulVec a r.y) = 0 := f a
    rw [error_eq,sub_eq_zero,sub_eq_iff_eq_add] at e
    exact e.trans (add_comm _ _)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · have d := q r.d
    rw [show r.A _ = 1 from r.g.ad,show r.N _ = 0 from r.g.nd,one_smul,zero_smul,add_zero] at d
    exact d
  have d := q r.e
  rw [show r.A _ = 0 from r.g.ae,show r.N _ = 1 from r.g.ne,one_smul,zero_smul,zero_add] at d
  exact d

theorem radial (T : contents r) (h : ∀ a, test r.F r.i r.j r.y a T = 0)
    {x : V} (k : OpenSlot r.F r.i r.j (vecMulVec x r.y)) :
    ∃ B, Twv.diag r.F (vecMulVec x r.y) T.1 = record r.F r.i r.j B := by
  have e : error r.F r.i r.j T (vecMulVec x r.y) = 0 := h x
  rw [error_eq,k.1,k.2,zero_smul,zero_smul,sub_zero,sub_zero] at e
  obtain ⟨B,q⟩ := (Submodule.Quotient.mk_eq_zero _).mp e
  exact ⟨B,q.symm⟩

theorem surface (T : contents r) {b : V} (h : Fits r b T) (a : V) :
    ∃ B, Twv.diag r.F (r.surface b a) T.1 = record r.F r.i r.j B := by
  have q := make_test r b a T.1
  rw [determined r h,h.2.2] at q
  obtain ⟨B,k⟩ := (Submodule.Quotient.mk_eq_zero _).mp q.symm
  exact ⟨B,k.symm⟩

theorem from_data (two : r.I.card = 2) {b : V} {T : contents r} (h : Fits r b T) :
    ∃ B ∈ r.onPlane b, T = make r (divide r B.val) := by
  obtain ⟨B,hB⟩ := radial r T h.2.1 (X_open r)
  obtain ⟨C,hC⟩ := radial r T h.2.1 (P_open r)
  have eq := swap (X_open r) (P_open r) hB hC
  have y := r.pair_rows eq
  let W : r.pairSpace := ⟨B,(r.pair_mem B).mpr ⟨C,eq⟩⟩
  have mate : r.mate W = C := r.xinj ((r.mate_eq W).trans eq.symm)
  have o (a) : OpenSlot r.F r.i r.j (r.surface b a) := ⟨r.adjust_A _,r.adjust_N _⟩
  refine ⟨W, r.onPlane_iff.mpr ⟨?_,?_⟩,?_⟩
  · obtain ⟨H,e⟩ := surface r T h r.p
    have k := exchange r.correct (X_open r) (o r.p) hB e
    rw [vecMulVec_mul,r.surface_mul _ _ _ y.1] at k
    have j := congrArg (probe r.q) k
    rw [probe_outer,probe_outer,r.pure.qx,zero_smul,eq_comm,smul_eq_zero] at j
    exact j.resolve_left r.pure.qp
  · obtain ⟨H,e⟩ := surface r T h r.x
    have k := exchange r.correct (P_open r) (o r.x) hC e
    rw [vecMulVec_mul,r.surface_mul _ _ _ y.2] at k
    have j := congrArg (probe r.q) k
    rw [probe_outer,probe_outer,r.pure.qx,zero_smul,smul_eq_zero] at j
    rw [j.resolve_left r.pure.qp,vecMulVec_zero,eq_comm,vecMulVec_eq_zero] at k
    rw [mate]
    exact k.resolve_left r.g.toFrame.left_ne
  have a := divide_active r B
  have v : T.1 = divide r B := sub_eq_zero.mp (diag_inj r two
    (by simp [active,h.1.1,h.1.2,a.1,a.2]) (by rw [map_sub,hB,divide_at r two,sub_self]))
  exact (determined r h).symm.trans (congrArg (make r) v)

def encode : r.pairSpace →ₗ[ℂ] contents r :=
  (make r).comp ((divide r).comp r.pairSpace.subtype)

theorem encode_inj (two : r.I.card = 2) : Function.Injective (encode r) := by
  intro u v e
  have q : divide r u.val = divide r v.val := congrArg Prod.fst e
  apply Subtype.ext
  apply record_inj r
  rw [← divide_at r two,← divide_at r two,q]

theorem encode_section (two : r.I.card = 2) (g : r.Covered)
    (sm : finrank ℂ r.simult = 12) {D : V →ₗ[ℂ] r.pairSpace}
    (d : ∀ c, D c ∈ r.onPlane c) : (encode r).comp D ∈ sys r := by
  intro c
  refine ⟨divide_active r (D c).val,fun a => ?_⟩
  exact (make_test r c a _).trans (divide_surface r two g sm (d c) a)

end Rank41.Slc

#print axioms Rank41.Slc.from_data
#print axioms Rank41.Slc.encode_section

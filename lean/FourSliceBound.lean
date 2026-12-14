import GainPower

/-! # An injective four-slice representation forces a second radial normal -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

theorem next_face (g : r.Covered) {a v : V} (e : (a,v) ∈ r.E)
    {M : Mat4} (m : Respects r.F r.X M) :
    r.route a ⟨r.scale r.P (r.face M),r.scale_kept (r.face_mem m)⟩ = r.splice v M := by
  apply LinearMap.ext
  intro z
  rw [route_apply,splice_apply,← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [mixed_scale]
  have k : out r.F (r.mixed a (r.face M) z) - vecMulVec (M *ᵥ z) a ∈ r.advance r.J :=
    by rw [mixed_face,sub_self]; exact Submodule.zero_mem _
  exact r.next_error g e (r.mixed_kept (r.face_mem m) a z) k

theorem injective_link (g : r.Covered) {a v : V} (e : (a,v) ∈ r.E)
    (inj : Function.Injective (r.bundle a)) {b : V}
    (h : Respects r.F r.X (vecMulVec r.x b)) :
    r.scale r.P (r.face (vecMulVec r.x b)) = r.face (vecMulVec r.p b) := by
  let M := vecMulVec r.p b
  let w : r.activeSpace := ⟨_,r.scale_kept (r.face_mem h)⟩
  obtain ⟨s,t⟩ := r.all_first g a M
  have k : r.bundle a (w,0,0) = r.splice a M := by
    rw [bundle_apply,zero_smul,zero_smul,zero_add,add_zero,r.next_face g e h,← r.splice_link e]
  have c := inj (k.trans t.symm)
  have u := congrArg Prod.snd c
  have res := g M (congrArg Prod.fst u.symm) (congrArg Prod.snd u.symm)
  have z : r.bundle a (⟨_,r.face_mem res⟩,0,0) = r.splice a M := by
    rw [bundle_apply,zero_smul,zero_smul,zero_add,add_zero,r.routed _ res]
  exact congrArg Subtype.val (congrArg Prod.fst (inj (k.trans z.symm)))

theorem new_normal {b : V}
    (h : Respects r.F r.X (vecMulVec r.x b))
    (e : r.scale r.P (r.face (vecMulVec r.x b)) = r.face (vecMulVec r.p b)) (B : r.pairSpace) :
    r.pairedGrid B b = 0 := by
  have k : send r.F (vecMulVec r.x b) (r.mate B) = send r.F (vecMulVec r.p b) B.val := by
    rw [← r.scale_x _ h,r.mate_eq,scale_exchange]
    funext i
    rw [scale_apply,send_apply,send_apply,← mul_assoc]
    exact congrArg (fun w : Word ℂ (Fin n) => w i * r.F.right i B.val) e
  have eq := congrArg (out r.F) k
  rw [recover _ r.correct,recover _ r.correct,vecMulVec_mul,vecMulVec_mul] at eq
  have t := congrArg (probe r.q) eq
  rw [probe_outer,probe_outer,r.pure.qx,zero_smul,eq_comm] at t
  have z := (smul_eq_zero.mp t).resolve_left r.pure.qp
  rw [z,vecMulVec_zero,vecMulVec_eq_zero] at eq
  exact Subtype.ext (Prod.ext z (eq.resolve_left r.g.toFrame.left_ne))

theorem two_normals {b : V} (nb : b ≠ 0) (bj : r.v ⬝ᵥ b = 0)
    (k : ∀ B, r.pairedGrid B b = 0) :
    finrank ℂ r.pairSpace ≤ 2 * finrank ℂ r.E := by
  let D := ray r.y ⊔ ray b
  have lt : ray r.y < D := by
    apply lt_of_le_of_ne le_sup_left
    intro e
    obtain ⟨c,q⟩ := Submodule.mem_span_singleton.mp
      ((sup_eq_left.mp e.symm) (Submodule.mem_span_singleton_self b))
    rw [← q,dotProduct_smul,dotProduct_comm r.v r.y,r.yv,smul_eq_mul,mul_one] at bj
    exact nb (q.symm.trans (by rw [bj,zero_smul]))
  have low := Submodule.finrank_lt_finrank_of_lt lt
  rw [show finrank ℂ (ray r.y) = 1 from finrank_span_singleton r.g.toFrame.right_ne] at low
  have s (B : r.pairSpace) : D ≤ LinearMap.ker (r.pairedGrid B) :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (r.grid_y B))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (k B))
  have inj : Function.Injective r.pairedGrid := by
    intro x y h
    apply r.placed_inj
    funext i
    exact LinearMap.congr_fun h _
  have t := rk_vanish r.pairedGrid D s
  rw [rk,LinearMap.finrank_range_of_inj inj,dimV] at t
  exact t.trans (Nat.mul_le_mul_right _ (by omega))

theorem four_slices (g : r.Strong) (m : n ≤ 38 + r.I.card) (gr : r.Graph)
    (d : finrank ℂ r.H = 3) (e : finrank ℂ r.E = 3) (j : finrank ℂ r.J ≤ 4) :
    finrank ℂ r.pairSpace ≤ 6 := by
  by_contra! high
  obtain ⟨a,v,f,full⟩ := r.four_gained g gr d high
  have inj := r.bundle_inj g.cov m e.ge j full
  obtain ⟨b,u,w,k,nb⟩ := common_zero_three r.score r.scoreN (dotLeft r.v)
  have h := g.cov (vecMulVec r.x b) u w
  have t := r.two_normals nb k (r.new_normal h (r.injective_link g.cov f inj h))
  omega

end Rank41.Radial

#print axioms Rank41.Radial.injective_link
#print axioms Rank41.Radial.four_slices

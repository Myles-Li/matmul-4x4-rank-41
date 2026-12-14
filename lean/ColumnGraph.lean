import MatchedColumn

/-! # The space of compatible first and second inputs -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


abbrev constraints (z : perp r.y) :=
  (atCol z.val).prod (LinearMap.pi (fun k : r.I => r.F.left k))
abbrev allowed (z : perp r.y) := LinearMap.ker (r.constraints z)

theorem allowed_dim (z : perp r.y) :
    12 ≤ r.I.card + finrank ℂ (r.allowed z) := by
  have t := (r.constraints z).finrank_range_add_finrank_ker
  have b := Submodule.finrank_le (LinearMap.range (r.constraints z))
  rw [finrank_prod,show finrank ℂ V = 4 by simp [V,V4],finrank_pi,Fintype.card_coe] at b
  rw [show finrank ℂ (M4 ℂ) = 16 by simp [M4,RectangularCompletion.Mat,finrank_matrix]] at t
  unfold allowed
  omega

variable {r} {z : perp r.y}

theorem kill_z (M : r.allowed z) : M.val *ᵥ z.val = 0 :=
  congrArg Prod.fst (show r.constraints z M = 0 from M.property)

theorem loses (M : r.allowed z) : Respects r.F r.X M := by
  intro k hk
  exact congrFun (congrArg Prod.snd (show r.constraints z M = 0 from M.property))
    ⟨k,(mem_zeros _ _).mpr hk⟩

theorem kill_outer (M : r.allowed z) (u : V) : M.val * vecMulVec z.val u = 0 := by
  rw [mul_vecMulVec,kill_z M,zero_vecMulVec]

theorem feed_mem (M : r.allowed z) (u : V) :
    send r.F M.val (vecMulVec z.val u) ∈ r.S := by
  rw [memS,recover _ r.correct,kill_outer M]
  exact ⟨rfl,fun k hk => by rw [send_apply,loses M k (r.silent k hk),zero_mul]⟩

variable (r) (z : perp r.y) (u : V)

def feed : r.allowed z →ₗ[ℂ] r.S :=
  ((pack r.F (vecMulVec z.val u)).domRestrict (r.allowed z)).codRestrict r.S
    (fun M => feed_mem M u)

def compareWords := (r.feed z u).coprod (-r.xWord)

abbrev Γ := LinearMap.ker (r.compareWords z u)

def firstOf : r.Γ z u →ₗ[ℂ] M4 ℂ :=
  (r.allowed z).subtype.comp ((LinearMap.fst ℂ _ _).domRestrict (r.Γ z u))

def secondOf : r.Γ z u →ₗ[ℂ] M4 ℂ :=
  r.U.subtype.comp ((LinearMap.snd ℂ _ _).domRestrict (r.Γ z u))

theorem word_eq (a : r.Γ z u) :
    send r.F (r.firstOf z u a) (vecMulVec z.val u) = send r.F r.X (r.secondOf z u a) := by
  have e : r.feed z u a.val.1 + -r.xWord a.val.2 = 0 := a.property
  exact congrArg Subtype.val (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact e :
    r.feed z u a.val.1 - r.xWord a.val.2 = 0))

theorem first_inj : Function.Injective (r.firstOf z u) := by
  intro a b eq
  refine Subtype.ext (Prod.ext (Subtype.ext eq) (Subtype.ext ?_))
  apply r.xinj
  change send r.F r.X (r.secondOf z u a) = send r.F r.X (r.secondOf z u b)
  rw [← word_eq,← word_eq,eq]

theorem crosses (a b : r.Γ z u) :
    r.firstOf z u a * r.secondOf z u b = r.firstOf z u b * r.secondOf z u a := by
  have ha : Respects r.F r.X (r.firstOf z u a) := loses a.val.1
  have hb : Respects r.F r.X (r.firstOf z u b) := loses b.val.1
  rw [← r.decode_x _ ha,← r.decode_x _ hb,← word_eq,← word_eq,decode_exchange]

theorem graph_dim {v : V} (al : r.Aligned z u v) :
    40 + finrank ℂ r.J ≤ n + finrank ℂ (r.Γ z u) := by
  have lo : LinearMap.range (r.compareWords z u) ≤ LinearMap.ker r.shift := by
    rintro _ ⟨⟨M,B⟩,rfl⟩
    change r.shift (r.feed z u M + -r.xWord B) = 0
    rw [map_add,map_neg]
    change r.decode r.P (send r.F M.val (vecMulVec z.val u)) +
      -r.decode r.P (send r.F r.X B) = 0
    rw [r.exchange_pair al M.val (loses M),kill_outer M,
      decode_x _ _ (r.g.pure_respects r.pure),vecMulVec_mul,
      show vecMul r.y B.val = 0 from B.property,vecMulVec_zero,neg_zero,add_zero]
  have a := Submodule.finrank_mono lo
  have b := r.shift.finrank_range_add_finrank_ker
  have c := (r.compareWords z u).finrank_range_add_finrank_ker
  rw [finrank_prod,r.dimU] at c
  have d := r.dimS
  have e := r.allowed_dim z
  unfold Γ J
  omega

theorem graph_unseen (a : r.Γ z u) (h : r.secondOf z u a = 0) :
    r.firstOf z u a ∈ unseen r.F (vecMulVec z.val u) := by
  change send r.F (r.firstOf z u a) (vecMulVec z.val u) = 0
  rw [word_eq,h,map_zero]

end Rank41.Radial

#print axioms Rank41.Radial.graph_dim
#print axioms Rank41.Radial.first_inj
#print axioms Rank41.Radial.crosses

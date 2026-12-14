import RadialData

/-! # The radial quotient and the two twelve-dimensional subspaces -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


theorem x_mem (B : r.U) : send r.F r.X B ∈ r.S := by
  have eq : vecMul r.y B.val = 0 := B.property
  rw [memS,recover _ r.correct,vecMulVec_mul,eq,vecMulVec_zero]
  exact ⟨rfl,fun k hk => by rw [send_apply,r.silent k hk,zero_mul]⟩

theorem p_mem (B : r.U) : send r.F r.P B ∈ r.S := by
  have eq : vecMul r.y B.val = 0 := B.property
  rw [memS,recover _ r.correct,vecMulVec_mul,eq,vecMulVec_zero]
  exact ⟨rfl,fun k hk => by
    rw [send_apply,r.g.pure_respects r.pure k (r.silent k hk),zero_mul]⟩

def xWord : r.U →ₗ[ℂ] r.S :=
  ((send r.F r.X).comp r.U.subtype).codRestrict r.S r.x_mem

def pWord : r.U →ₗ[ℂ] r.S :=
  ((send r.F r.P).comp r.U.subtype).codRestrict r.S r.p_mem

theorem xWord_inj : Function.Injective r.xWord := by
  intro u v h
  exact Subtype.ext (r.xinj (congrArg Subtype.val h))

theorem pWord_inj : Function.Injective r.pWord := by
  intro u v h
  exact Subtype.ext (r.pinj (congrArg Subtype.val h))

def both := LinearMap.range r.xWord ⊔ LinearMap.range r.pWord
abbrev Q := r.S ⧸ r.both

def pairedWord : r.pairSpace →ₗ[ℂ] r.S :=
  ((send r.F r.P).comp r.pairSpace.subtype).codRestrict r.S
    (fun B => r.p_mem ⟨B.val,r.pair_le B.property⟩)

theorem paired_inj : Function.Injective r.pairedWord := by
  intro u v h
  exact Subtype.ext (r.pinj (congrArg Subtype.val h))

theorem intersection :
    LinearMap.range r.xWord ⊓ LinearMap.range r.pWord = LinearMap.range r.pairedWord := by
  apply le_antisymm
  · rintro w ⟨⟨C,hC⟩,B,hB⟩
    have eq : send r.F r.X C = send r.F r.P B :=
      congrArg Subtype.val (hC.trans hB.symm)
    exact ⟨⟨B.val,(r.pair_mem _).mpr ⟨C,eq⟩⟩,hB⟩
  · rintro _ ⟨B,rfl⟩
    obtain ⟨C,eq⟩ := (r.pair_mem _).mp B.property
    exact ⟨⟨⟨C,(r.pair_rows eq).2⟩,Subtype.ext eq⟩,⟨⟨B.val,r.pair_le B.property⟩,rfl⟩⟩

theorem quotient_dim :
    finrank ℂ r.Q + 40 + r.I.card = n + finrank ℂ r.pairSpace := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range r.xWord) (LinearMap.range r.pWord)
  rw [intersection,LinearMap.finrank_range_of_inj r.paired_inj,
    LinearMap.finrank_range_of_inj r.xWord_inj,LinearMap.finrank_range_of_inj r.pWord_inj,
    dimU] at h
  change finrank ℂ r.both + finrank ℂ r.pairSpace = 12 + 12 at h
  have z := r.both.finrank_quotient_add_finrank
  change finrank ℂ r.Q + finrank ℂ r.both = finrank ℂ r.S at z
  have v := r.dimS
  omega

def shift : r.S →ₗ[ℂ] M4 ℂ := (r.decode r.P).comp r.S.subtype
abbrev J := LinearMap.range r.shift

theorem J_mem (M : M4 ℂ) :
    M ∈ r.J ↔ ∃ w ∈ r.S, r.decode r.P w = M := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w,w.property,rfl⟩
  · rintro ⟨w,h,eq⟩
    exact ⟨⟨w,h⟩,eq⟩

theorem dimJ : 28 + r.I.card + finrank ℂ r.J ≤ n := by
  have s : LinearMap.range r.xWord ≤ LinearMap.ker r.shift := by
    rintro _ ⟨B,rfl⟩
    change r.decode r.P (send r.F r.X B) = 0
    rw [decode_x _ _ (r.g.pure_respects r.pure),vecMulVec_mul,
      show vecMul r.y B.val = 0 from B.property,vecMulVec_zero]
  have k := Submodule.finrank_mono s
  rw [LinearMap.finrank_range_of_inj r.xWord_inj,dimU] at k
  have m := r.shift.finrank_range_add_finrank_ker
  have nS := r.dimS
  change 28 + r.I.card + finrank ℂ (LinearMap.range r.shift) ≤ n
  omega

end Rank41.Radial

#print axioms Rank41.Radial.quotient_dim
#print axioms Rank41.Radial.dimJ

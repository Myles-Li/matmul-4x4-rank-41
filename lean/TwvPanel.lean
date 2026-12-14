import TwvFirst

/-! # At least fifteen independent panel entries -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


open Pencil

abbrev panel (L : Submodule ℂ Mat4) (C E : Mat4) : Submodule ℂ Mat4 :=
  L.map (post C) ⊔ L.map (post E)

theorem west {L : Submodule ℂ Mat4} (C E : Mat4) {M : Mat4} (h : M ∈ L) :
    M * C ∈ panel L C E := Submodule.mem_sup_left ⟨M,h,rfl⟩

theorem east {L : Submodule ℂ Mat4} (C E : Mat4) {M : Mat4} (h : M ∈ L) :
    M * E ∈ panel L C E := Submodule.mem_sup_right ⟨M,h,rfl⟩

theorem panel_hull {L : Submodule ℂ Mat4} {C E : Mat4} {S : Submodule ℂ Mat4}
    (a : ∀ M ∈ L, M*C ∈ S) (b : ∀ M ∈ L, M*E ∈ S) : panel L C E ≤ S := by
  apply sup_le
  · rintro _ ⟨M,hM,rfl⟩; exact a M hM
  · rintro _ ⟨M,hM,rfl⟩; exact b M hM

theorem in_orth {L D : Submodule ℂ Mat4} {C : Mat4}
    (a : ∀ M ∈ L, M*C ∈ D) {X : Mat4} (h : X ∈ orthMat D) :
    X * C.transpose ∈ orthMat L := by
  apply (orthMat_iff _ _).mpr
  intro M hM
  rw [adjoint]
  exact (orthMat_iff _ _).mp h _ (a _ hM)

theorem panel_lower (e : Eligible (entries r.A) (entries r.N)) {C E : Mat4}
    (high : ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 → 3 ≤ (a • C + b • E).rank)
    (sep : ∀ v : V, C *ᵥ v = 0 → E *ᵥ v = 0 → v = 0) :
    15 ≤ finrank ℂ (panel (firstSlot r) C E) := by
  let L := firstSlot r
  let D := panel L C E
  have a (X : orthMat D) : X.val * C.transpose ∈ orthMat L :=
    in_orth (fun _ h => west C E h) X.property
  have b (X : orthMat D) : X.val * E.transpose ∈ orthMat L :=
    in_orth (fun _ h => east C E h) X.property
  have inject (X : orthMat D) (ne : X ≠ 0) : 1 < X.val.rank := by
    by_contra! low
    have w := first_clean e (a X) ((Matrix.rank_mul_le_left _ _).trans low)
    have z := first_clean e (b X) ((Matrix.rank_mul_le_left _ _).trans low)
    apply ne
    apply Subtype.ext
    apply Matrix.vecMul_injective
    funext u
    dsimp only
    rw [Submodule.coe_zero,vecMul_zero]
    apply sep
    · rw [← mulVec_transpose,mulVec_mulVec,show C * X.val.transpose = (X.val * C.transpose).transpose by rw [transpose_mul,transpose_transpose]]
      simp [w]
    · rw [← mulVec_transpose,mulVec_mulVec,show E * X.val.transpose = (X.val * E.transpose).transpose by rw [transpose_mul,transpose_transpose]]
      simp [z]

  by_contra! small
  change finrank ℂ D < 15 at small
  have d := orthMat_dim D
  have l := orthMat_dim L
  have j : finrank ℂ L = 14 := first_dim _
  rw [j] at l
  let P := ((post C.transpose).domRestrict (orthMat D)).codRestrict (orthMat L) a
  let Q := ((post E.transpose).domRestrict (orthMat D)).codRestrict (orthMat L) b
  rcases singular_member P Q (by omega) (by omega) with ⟨X,hx,k⟩ | ⟨t,X,hx,k⟩
  · have h : 3 ≤ C.rank := by simpa using high 1 0 (Or.inl one_ne_zero)
    exact absurd (kill_rank (show X.val * C.transpose = 0 from congrArg Subtype.val k) h)
      (not_le_of_gt (inject _ hx))
  · have h := high (-t) 1 (Or.inr one_ne_zero)
    have w : X.val * E.transpose = t • (X.val * C.transpose) := congrArg Subtype.val k
    have z : X.val * (-t • C + (1:ℂ) • E).transpose = 0 := by
      rw [one_smul,transpose_add,transpose_smul,Matrix.mul_add,Matrix.mul_smul,w,
        neg_smul,neg_add_cancel]
    exact absurd (kill_rank z h) (not_le_of_gt (inject _ hx))

end Rank41.Twv

#print axioms Rank41.Twv.panel_lower

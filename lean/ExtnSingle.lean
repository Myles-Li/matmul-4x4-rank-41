import ExtnOperator

/-! # Choosing the physical correction of a single operator -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def Reduced (L : Operator) :=
  ∀ (v : V) (f : V →ₗ[ℂ] ℂ) (C : Mat4),
    (∀ a : V, L a + vecMulVec a v = f a • C) → v = 0

theorem rank_one_reduced (L : Operator) (g : V →ₗ[ℂ] ℂ) (D : Mat4)
    (h : ∀ a, L a = g a • D) : Reduced L := by
  intro v f C k
  obtain ⟨a,hf,hg,_,n⟩ := common_zero_three f g 0
  have t := k a
  rw [h,hg,hf,zero_smul,zero_smul,zero_add,vecMulVec_eq_zero] at t
  exact t.resolve_left n

theorem reduce (L : Operator) : ∃ v : V, Reduced (L + colOuter v) := by
  by_cases h : Reduced L
  · exact ⟨0,by simpa [show colOuter (0 : V) = 0 by ext; simp]⟩
  unfold Reduced at h
  push Not at h
  obtain ⟨v,f,C,h,_⟩ := h
  exact ⟨v,rank_one_reduced _ f C h⟩

structure Single where
  T₀ : Operator
  σ : V → Words n →ₗ[ℂ] V
  β : V →ₗ[ℂ] Words n →ₗ[ℂ] ℂ
  red : Reduced T₀
  read : ∀ b a, ∀ w ∈ r.simult, r.decode (r.surface b a) w =
    vecMulVec a (σ b w) + β b w • T₀ a
  off : ∀ b, ∀ w ∈ r.realWords, β b w = 0
  span : ∀ w ∈ r.simult, (∀ b, β b w = 0) → w ∈ r.realWords

theorem get_single (sm : finrank ℂ r.simult = 14) (l : r.layer = r.realWords)
    (m : ∀ b, rk (restricted r b) ≤ 1) : Nonempty (Single r) := by
  obtain ⟨U,nu,k⟩ := plane_of_lines r sm l m
  obtain ⟨f,nf⟩ := separate nu
  let h : Operator →ₗ[ℂ] ℂ := (f U)⁻¹ • f
  let β := (LinearMap.compRight ℂ h).comp (response r)
  have bh (b : V) (w : Words n) : β b w = (f U)⁻¹ * f (response r b w) := rfl
  have u (b) (w) (hw : w ∈ r.simult) : response r b w = β b w • U := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (k b w hw)
    rw [bh,← hc,map_smul,smul_eq_mul,mul_comm c,← mul_assoc,inv_mul_cancel₀ nf,one_mul]
  obtain ⟨v,hv⟩ := reduce U
  let σ := fun b => r.signal b - (β b).smulRight v
  refine ⟨⟨U + colOuter v,σ,β,hv,?_,?_,?_⟩⟩
  · intro b a w hw
    have e := LinearMap.congr_fun (u b w hw) a
    rw [response_apply,LinearMap.smul_apply] at e
    change _ = vecMulVec a (r.signal b w - β b w • v) +
      β b w • (U a + vecMulVec a v)
    rw [vecMulVec_sub,vecMulVec_smul,smul_add,sub_eq_iff_eq_add.mp e]
    abel
  · intro b w hw
    have q := (in_layer r (r.real_sub hw)).mp (l.ge hw) b
    rw [bh,q,map_zero,mul_zero]
  · intro w hw t
    apply l.le
    apply (in_layer r hw).mpr
    intro b
    rw [u _ _ hw,t,zero_smul]

variable {r}
namespace Single

theorem base (s : Single r) (g : r.Covered) (b : V) {B : Mat4} (hy : vecMul r.y B = 0) :
    s.σ b (send r.F r.X B) = vecMul b B := by
  have a : send r.F r.X B ∈ r.realWords := ⟨B,hy,rfl⟩
  have t := s.read b unit0 _ (r.real_sub a)
  rw [s.off _ _ a,zero_smul,add_zero,r.decode_x _ (r.surface_off g _ _),r.surface_mul _ _ _ hy,
    ← sub_eq_zero,← vecMulVec_sub,vecMulVec_eq_zero] at t
  exact (sub_eq_zero.mp (t.resolve_left (by simp [unit0]))).symm

theorem separate (s : Single r) (g : r.Covered) {w : Words n} (hw : w ∈ r.simult)
    (h : ∀ c, s.β c w = 0) (k : ∀ c, s.σ c w = 0) : w = 0 := by
  obtain ⟨B,hy,rfl⟩ := r.in_real.mp (s.span w hw h)
  have e : B = 0 := by
    apply Matrix.vecMul_injective
    funext c
    change vecMul c B = vecMul c 0
    rw [vecMul_zero,← s.base g _ hy,k]
  rw [e,map_zero]

end Single
end Rank41.Extn

#print axioms Rank41.Extn.get_single

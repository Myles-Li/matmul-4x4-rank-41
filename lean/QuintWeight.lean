import QuintTotal

/-! # Two first readings weighted by a common test -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


abbrev Domain (r : Radial 40) := firstSlot r × firstSlot r

def shift (r : Radial 40) : Domain r →ₗ[ℂ] Words 40 :=
  let L := (labels r.F).domRestrict (firstSlot r)
  L.comp (LinearMap.snd ℂ _ _) - (r.scale r.P).comp (L.comp (LinearMap.fst ℂ _ _))

def weight (r : Radial 40) (C : Mat4) : Words 40 := fun i => pairing (r.F.output i) C

def weighted (r : Radial 40) (C : Mat4) := (filterWord (weight r C)).comp (shift r)

theorem shift_eq (x : Domain r) (i) :
    shift r x i = r.F.left i x.2.val - r.ratio i * r.F.left i x.1.val := rfl

theorem weighted_eq (x : Domain r) (C : Mat4) (i) :
    weighted r C x i = weight r C i * shift r x i := rfl

theorem shifted_off (c : r.Covered) (x : Domain r) : shift r x ∈ supportedOff r.I := by
  apply (Rank41.off_iff _ _).mpr
  intro i h
  rw [shift_eq,Pencil2.label_off c x.1.property h,Pencil2.label_off c x.2.property h,
    mul_zero,sub_zero]

theorem product (c : r.Covered) (x : Domain r) {C : Mat4} (m : C ∈ r.firstPanel)
    (B : Mat4) :
    weighted r C x ⬝ᵥ (fun i => r.F.right i B) =
    pairing C (x.2.val * B) - pairing (r.nextTest C) (x.1.val * B) := by
  rw [← recover r.F r.correct,← recover r.F r.correct,r.pair_out,r.pair_out,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [weighted_eq,shift_eq,send_apply,send_apply]
  by_cases p : i ∈ r.I
  · rw [Pencil2.label_off c x.1.property p,Pencil2.label_off c x.2.property p]
    simp
  rw [r.test_ratio m p]
  unfold weight
  ring

def Total (r : Radial 40) (C : Mat4) := ∀ i, i ∉ r.I → weight r C i = 0 →
  ∀ D ∈ r.firstPanel, weight r D i = 0

theorem all_weight (c : r.Covered) {x : Domain r} {C : Mat4} (t : Total r C)
    (h : weighted r C x = 0) {D : Mat4} (m : D ∈ r.firstPanel) :
    weighted r D x = 0 := by
  funext i
  rw [weighted_eq,Pi.zero_apply]
  by_cases k : i ∈ r.I
  · rw [(Rank41.off_iff _ _).mp (shifted_off c x) i k,mul_zero]
  have u : weight r C i * shift r x i = 0 := congrFun h i
  exact mul_eq_zero.mpr ((mul_eq_zero.mp u).imp_left (fun g => t _ k g _ m))

theorem read_link (c : r.Covered) {x : Domain r} {C : Mat4} (t : Total r C)
    (h : weighted r C x = 0) (b : V) : Link r (x.1.val *ᵥ b) (x.2.val *ᵥ b) := by
  intro D m z
  have l := product c x m (vecMulVec b z)
  rw [all_weight c t h m,zero_dotProduct,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec,
    pairing_outer,pairing_outer] at l
  exact (sub_eq_zero.mp l.symm).symm

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.product
#print axioms Rank41.Radial.Quint.read_link

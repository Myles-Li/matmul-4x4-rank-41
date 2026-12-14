import CyclicObservation

/-! # Vanishing in every detected direction -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

namespace Motion
variable (m : Motion X y)

omit [FiniteDimensional ℂ X] in
theorem tangent_eval {L : Submodule ℂ Mat4} {η q : X} {v d : V}
    (a : ∀ i, m.stepAt v i q = d i • η) (f : X →ₗ[ℂ] L) :
    m.evaluation L f q = (f q).val *ᵥ v + (f η).val *ᵥ d := by
  have t (i) : m.action.op i q = v i • q + d i • η := by
    have u := a i
    rw [m.step_eq,sub_eq_iff_eq_add,add_comm] at u
    exact u
  rw [m.evaluation_at]
  conv_rhs => rw [← coord_sum v,← coord_sum d,Matrix.mulVec_sum,Matrix.mulVec_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [t,map_add,map_smul,map_smul,Submodule.coe_add,Submodule.coe_smul,
      Submodule.coe_smul,add_mulVec,smul_mulVec,smul_mulVec,mulVec_smul,mulVec_smul]
    rfl

end Motion

variable {r : Radial 40} {m : Model X y} {v : V}

namespace Root
variable (b : Root m v) (w : Rows r m)

theorem blind {g : (Target X)} (p : b.h ∈ w.image) (h : g ∈ w.image)
    (t : b.Tangent g) {f : (Source X r)} (l : f ∈ m.dual.solutions (firstSlot r)) (d : w.p f = 0) :
    (f (b.point g)).val *ᵥ v = 0 := by
  have z : send r.F (f (b.point g)).val (vecMulVec v (b.h m.z)) = 0 := by
    funext a
    change r.F.left a (f (b.point g)).val * r.F.right a (vecMulVec v (b.h m.z)) = 0
    by_cases k : a ∈ r.I
    · have u := first_iff.mp (f (b.point g)).property
      rw [w.cov _ u.1 u.2 _ (r.silent _ k),zero_mul]
    by_cases e : r.F.right a (vecMulVec v (b.h m.z)) = 0
    · rw [e,mul_zero]
    obtain ⟨j,c,rfl⟩ := h
    obtain ⟨x,u⟩ := b.observe w k e p c t
    have a0 : m.assembled (w.p f) x = 0 := by rw [d];rfl
    rw [← u,w.formula _ k f l,a0,map_zero,zero_mul]
  have e := recover _ r.correct (f (b.point g)).val (vecMulVec v (b.h m.z))
  rw [z,map_zero,mul_vecMulVec,eq_comm,vecMulVec_eq_zero] at e
  exact e.resolve_right b.nonzero

theorem blocks (p : b.h ∈ w.image) {g : (Target X)} (h : g ∈ w.image)
    (t : b.Tangent g) : ∀ M ∈ w.missing b.eta, M *ᵥ b.direction g = 0 := by
  rintro _ ⟨f,⟨l,d⟩,rfl⟩
  have e := m.dual.tangent_eval (b.step_point t) f
  rw [b.blind w p h t l (LinearMap.mem_ker.mp d),zero_add,LinearMap.mem_ker.mp l,
    LinearMap.zero_apply] at e
  exact e.symm

end Root

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Root.blocks

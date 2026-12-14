import VerticalSlice

/-! # A nonzero residual row has a detector away from the pure labels -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

theorem external (p : d.Intact) {u : r.pairSpace} (k : u ∈ v.space)
    {M : Mat4} (m : M ∈ v.input) (n : v.residual u M ≠ 0) :
    ∃ i ∉ v.flat, r.F.right i (vecMulVec v.z (v.residual u M)) ≠ 0 := by
  obtain ⟨x,h⟩ := ((t.pool_iff _).mp v.ps).1.2.2
  obtain ⟨y,l⟩ := ((t.pool_iff _).mp v.pw).1.2.2
  obtain ⟨w,c⟩ := ((t.pool_iff _).mp (show v.mixed u ∈ t.pool from k)).1.2.2
  let R := v.residual u
  let j := R M
  let I := {i : Fin 40 // i ∉ r.I ∧ r.F.right i (vecMulVec v.z j) ≠ 0}
  let V' (i : I) := vectorAt d u x y i.val
  by_contra! bad
  have one (i : I) : i.val ∈ v.flat := by
    by_contra e
    exact i.property.2 (bad i.val e)
  have live (i : I) : ¬ perp v.z ≤ perp (V' i) := by
    intro a
    have q : V' i ∈ ray v.z :=
      annihilator_ray fun b m => (dotProduct_comm _ _).trans (a m)
    obtain ⟨b,e⟩ := Submodule.mem_span_singleton.mp q
    have z := vector_orthogonal d u x y i.val
    change r.y ⬝ᵥ V' i = 0 at z
    rw [← e,dotProduct_smul,v.norm,smul_eq_mul,mul_one] at z
    have g := v.flat_relation p c h l (one i) i.property.1 m
    have eq : vectorAt d u x y i.val = 0 := e.symm.trans (by rw [z,zero_smul])
    rw [eq,mulVec_zero,map_zero,add_zero] at g
    exact i.property.2 g
  obtain ⟨a,b,f⟩ := avoid_spaces (fun i => perp (V' i)) live
  obtain ⟨i,hi,e⟩ := v.detector n
  have na : a ≠ 0 := fun a0 => f ⟨i,hi,e⟩ (a0.symm ▸ Submodule.zero_mem _)
  have t := Blind.first v.input_dim.ge (v.restriction p c)
  have q : 9 ≤ finrank ℂ (v.input ⊓ LinearMap.ker R : Submodule ℂ Mat4) :=
    (show ∀ a b : ℕ, 10 ≤ a+b → b ≤ 1 → 9 ≤ a by intros;omega) _ _ t.enough (t.line v.nz)
  obtain ⟨z,nz,kz⟩ := meet_column (W := v.input ⊓ LinearMap.ker R) v.nz
    (fun _ t => t.1.2) q b na
  apply nz
  apply v.recover_form n
  intro i d' e'
  let o : I := ⟨i,d',e'⟩
  have g := v.flat_relation p c h l (one o) d' kz.1
  have s : a ⬝ᵥ vectorAt d u x y i ≠ 0 := fun e => f o ((dotProduct_comm _ _).trans e)
  rw [show v.residual u (vecMulVec z a) = 0 from kz.2,vecMulVec_zero,map_zero,zero_add,
    outer_apply,map_smul] at g
  exact (smul_eq_zero.mp g).resolve_left s

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.external

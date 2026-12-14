import ExtraGaugeRank

/-! # Choosing a maximal test up to scaling the second direction -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
namespace Turn

variable {F : Square ℂ (Fin 40)} {k : Key} {y : V} {Q : Tensor}

local instance (k : Key) : AddCommGroup (domain k) :=
  Module.addCommMonoidToAddCommGroup ℂ

def Choice (F : Square ℂ (Fin 40)) (y : V) := ∀ k : Key,
  ∃ b, ∀ u v, rk (test F k u v) ≤ rk (test F k y b)

theorem peak_one {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (A : X →ₗ[ℂ] Y) (L R : V →ₗ[ℂ] X →ₗ[ℂ] Y) :
    Selectable (fun y => ∃ b, ∀ u v, rk (A + L u + R v) ≤ rk (A + L y + R b)) := by
  let e := (Module.finBasis ℂ X).equivFun
  let f := (Module.finBasis ℂ Y).equivFun
  let _ : NormedAddCommGroup X := NormedAddCommGroup.induced _ _ e e.injective
  let _ : NormedSpace ℂ X := NormedSpace.induced ℂ _ _ e
  let _ : NormedAddCommGroup Y := NormedAddCommGroup.induced _ _ f f.injective
  let _ : NormedSpace ℂ Y := NormedSpace.induced ℂ _ _ f
  have p := pair_peak (fun _ : Unit => A) (fun _ => L) (fun _ => R)
  unfold PairPeak at p
  simp only [forall_const] at p
  exact p

theorem selectable (F : Square ℂ (Fin 40)) : Selectable (Choice F) := by
  apply finite_conditions
  intro j
  simp only [separate]
  exact peak_one _ _ _

def Guide (F : Square ℂ (Fin 40)) (k : Key) (y b : V) :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ u v, rk (test F k u v) ≤ rk (test F k y (c • b))

theorem Guide.through (g : Guide F k y b) (m : Has F k y b) (z w : V) : Has F k z w := by
  obtain ⟨c,n,h⟩ := g
  exact promote (h z w) (m.scale n)

theorem guide_open (p : Choice F y) (j : Key) : General (Guide F j y) := by
  obtain ⟨b,hb⟩ := p j
  refine ⟨⟨b,1,one_ne_zero,by rwa [one_smul]⟩,?_⟩
  rintro v ⟨c,n,h⟩ w
  have p := (inv_injective (G := ℂ)).tendsto_cofinite.eventually
    (affine_test (test F j y (c • v)) (last F j (c • w)) 0)
  filter_upwards [p,eventually_cofinite_ne 0] with t ht nt
  rw [zero_smul,sub_zero] at ht
  refine ⟨-(t⁻¹*c),neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero nt) n),fun u z => ?_⟩
  apply ((h u z).trans ht).trans
  have e : -(t⁻¹*c) • (w-t • v) = c • v - t⁻¹ • (c • w) := by
    rw [neg_smul,smul_sub,smul_smul,smul_smul,mul_right_comm,inv_mul_cancel₀ nt,one_mul]
    abel
  rw [e,separate,separate,map_sub,map_smul _ (t⁻¹),← add_sub_assoc]
end Turn

end Rank41.Extra

#print axioms Rank41.Extra.Turn.selectable
#print axioms Rank41.Extra.Turn.guide_open
#print axioms Rank41.Extra.Turn.Guide.through

import SevenPairs

/-! # Four-variable forms from reciprocal pairings -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

def slot (C : Submodule ℂ (End ℂ V)) : V →ₗ[ℂ] V →ₗ[ℂ] Covect C where
  toFun a :=
    { toFun := fun b => (dotLeft b).comp ((LinearMap.applyₗ a).domRestrict C)
      map_add' := fun b c => LinearMap.ext fun u => add_dotProduct b c (u.val a)
      map_smul' := fun k b => LinearMap.ext fun u => smul_dotProduct k b (u.val a) }
  map_add' a b := LinearMap.ext fun c => LinearMap.ext fun u => by
    change c ⬝ᵥ u.val (a+b) = c ⬝ᵥ u.val a + c ⬝ᵥ u.val b
    rw [map_add,dotProduct_add]
  map_smul' k a := LinearMap.ext fun c => LinearMap.ext fun u => by
    change c ⬝ᵥ u.val (k • a) = k • (c ⬝ᵥ u.val a)
    rw [map_smul,dotProduct_smul]

theorem slot_eq (g : Net C y) (a b : V) : slot C a b = slot C b a :=
  LinearMap.ext fun T => g.sym T.val T.property b a

theorem slot_faithful {T : C} (h : ∀ a b, slot C a b T = 0) : T = 0 :=
  Subtype.ext (LinearMap.ext (fun a => dot_tests (h a)))

abbrev Four := V →ₗ[ℂ] V →ₗ[ℂ] End ℂ V

def fourth (C : Submodule ℂ (End ℂ V)) : reciprocal C →ₗ[ℂ] Four where
  toFun Q := ((LinearMap.llcomp ℂ V (Covect C) (End ℂ V)) (C.subtype.comp Q.val)).comp (slot C)
  map_add' Q S := LinearMap.ext fun _ => LinearMap.ext fun _ =>
    Submodule.coe_add (Q.val _) (S.val _)
  map_smul' k Q := LinearMap.ext fun _ => LinearMap.ext fun _ =>
    Submodule.coe_smul k (Q.val _)

theorem fourth_at (Q : reciprocal C) (a b : V) :
    fourth C Q a b = (Q.val (slot C a b)).val := rfl

theorem fourth_inj (C : Submodule ℂ (End ℂ V)) : Function.Injective (fourth C) := by
  let : AddCommGroup (reciprocal C) := Module.addCommMonoidToAddCommGroup ℂ
  apply (injective_iff_map_eq_zero _).mpr
  intro Q h
  apply Subtype.ext
  apply LinearMap.ext
  intro l
  change Q.val l = 0
  apply slot_faithful
  intro a b
  rw [show slot C a b (Q.val l) = l (Q.val (slot C a b)) from Q.property _ _]
  have z : Q.val (slot C a b) = 0 :=
    Subtype.ext (LinearMap.congr_fun (LinearMap.congr_fun h a) b)
  rw [z,map_zero]

end Rank41.Seven

#print axioms Rank41.Seven.fourth_inj

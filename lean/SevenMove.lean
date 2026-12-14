import SevenEight

/-! # Contractions on the eight-dimensional space -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Net
variable (g : Net C y)

def raise : cubic C ≃ₗ[ℂ] admissible C :=
  (LinearEquiv.ofBijective (toThird g) g.eight.2).symm

def moveBy (a : V) : End ℂ (cubic C) :=
  (((LinearMap.applyₗ a).comp (fourth C)).comp
    ((admissible C).subtype.comp g.raise.toLinearMap)).codRestrict _
    (fun x => fourth_cubic g (g.raise x).property a)

def move : V →ₗ[ℂ] End ℂ (cubic C) where
  toFun := g.moveBy
  map_add' a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (fourth C (g.raise x).val).map_add a b
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (fourth C (g.raise x).val).map_smul c a

theorem unit (x : cubic C) : g.move y x = x :=
  (LinearEquiv.ofBijective (toThird g) g.eight.2).apply_symm_apply x

theorem swap (a b : V) (x : cubic C) :
    (g.move a x).val b = (g.move b x).val a := fourth_swap g _ _ _

theorem read (a : V) (x : cubic C) :
    (g.move a x).val y = x.val a := by rw [g.swap,g.unit]

theorem twice (a b : V) (x : cubic C) :
    (g.move a (g.move b x)).val y y = x.val b a := by
  rw [g.read,(g.move b x).property.2,g.read]

theorem triple (a b c : V) (x : cubic C) :
    y ⬝ᵥ (g.move a (g.move b (g.move c x))).val y y = a ⬝ᵥ x.val b c := by
  rw [g.twice,g.sym _ ((g.move c x).property.1 _),(g.move c x).property.2 b y,g.read,
    x.property.2 c b]

end Net

end Rank41.Seven

#print axioms Rank41.Seven.Net.read
#print axioms Rank41.Seven.Net.triple

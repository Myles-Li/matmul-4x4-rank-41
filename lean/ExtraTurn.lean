import ExtraSingleRelation

/-! # Quadratic tensors in two vector coordinates -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
namespace Turn

abbrev U := V × V
abbrev D := U →ₗ[ℂ] ℂ
abbrev Tensor := D →ₗ[ℂ] U

def Balanced (Q : Tensor) : Prop := ∀ l m : D, l (Q m) = m (Q l)
def Light (Q : Tensor) : Prop := ∀ l : V →ₗ[ℂ] ℂ, (Q (l.comp (LinearMap.snd ℂ V V))).2 = 0

def imageOf {E G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup G] [Module ℂ G]
    (A : E →ₗ[ℂ] G) (Q : (E →ₗ[ℂ] ℂ) →ₗ[ℂ] E) : (G →ₗ[ℂ] ℂ) →ₗ[ℂ] G where
  toFun l := A (Q (l.comp A))
  map_add' l m := by rw [LinearMap.add_comp,map_add,map_add]
  map_smul' c l := by rw [LinearMap.smul_comp,map_smul,map_smul]; rfl

theorem image_at {E G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup G] [Module ℂ G]
    (A : E →ₗ[ℂ] G) (Q : (E →ₗ[ℂ] ℂ) →ₗ[ℂ] E) (l : G →ₗ[ℂ] ℂ) :
    imageOf A Q l = A (Q (l.comp A)) := rfl

theorem image_nonzero {E G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup G] [Module ℂ G]
    {A : E →ₗ[ℂ] G} (a : Function.Injective A) {Q : (E →ₗ[ℂ] ℂ) →ₗ[ℂ] E} (q : Q ≠ 0) :
    imageOf A Q ≠ 0 := by
  obtain ⟨L,h⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr a)
  intro e
  apply q
  apply LinearMap.ext
  intro l
  have g := LinearMap.congr_fun e (l.comp L)
  rw [image_at,LinearMap.comp_assoc,h,LinearMap.comp_id,LinearMap.zero_apply] at g
  exact a (g.trans (map_zero A).symm)

def dual (y b : V) (M : Mat4 →ₗ[ℂ] ℂ) : D :=
  (M.comp (colOuter y)).coprod (M.comp (colOuter b))

theorem dual_at (y b : V) (M : Mat4 →ₗ[ℂ] ℂ) (x : U) :
    dual y b M x = M (vecMulVec x.1 y) + M (vecMulVec x.2 b) := rfl

abbrev Key := Fin 40 × Fin 40 × Finset (Fin 40)

structure Sol (F : Square ℂ (Fin 40)) (k : Key) (y b : V) (Q : Tensor) : Prop where
  sym : Balanced Q
  left : Q (dual y b (F.left k.1)) = 0
  right : Q (dual y b (F.left k.2.1)) = 0
  outside : ∀ i ∈ k.2.2, dual y b (F.left i) (Q (dual y b (F.left i))) = 0

def Has (F : Square ℂ (Fin 40)) (k : Key) (y b : V) :=
  ∃ Q, Q ≠ 0 ∧ Sol F k y b Q ∧ Light Q

end Turn

end Rank41.Extra

#print axioms Rank41.Extra.Turn.image_nonzero

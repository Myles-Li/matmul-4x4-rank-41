import ExtraTurn

/-! # Transport under a change of the two normals -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
namespace Turn

variable {F : Square ℂ (Fin 40)} {k : Key} {y : V} {Q : Tensor}

def shear (t c : ℂ) : U →ₗ[ℂ] U :=
  (LinearMap.fst ℂ V V).prod (t • LinearMap.fst ℂ V V + c • LinearMap.snd ℂ V V)

theorem shear_at (t c : ℂ) (x : U) : shear t c x = (x.1,t • x.1 + c • x.2) := rfl

theorem shear_inj (t : ℂ) {c : ℂ} (h : c ≠ 0) : Function.Injective (shear t c) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,z⟩ e
  obtain ⟨a,d⟩ := Prod.mk.inj (show (x,t • x + c • z) = (0,0) from e)
  rw [a,smul_zero,zero_add] at d
  exact Prod.ext a ((smul_eq_zero.mp d).resolve_left h)

theorem dual_shear (t c : ℂ) (M : Mat4 →ₗ[ℂ] ℂ) :
    (dual y b M).comp (shear t c) = dual (y + t • b) (c • b) M := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,dual_at,dual_at,shear_at]
  simp only [add_vecMulVec,smul_vecMulVec,vecMulVec_add,vecMulVec_smul,map_add,map_smul]
  abel

theorem Sol.shear {t c : ℂ} (m : Sol F k (y+t • b) (c • b) Q) :
    Sol F k y b (Turn.imageOf (Turn.shear t c) Q) := by
  constructor
  · intro l n
    exact m.sym (l.comp (Turn.shear t c)) (n.comp (Turn.shear t c))
  · rw [image_at,dual_shear,m.left,map_zero]
  · rw [image_at,dual_shear,m.right,map_zero]
  intro i h
  rw [image_at,dual_shear,← LinearMap.comp_apply,dual_shear]
  exact m.outside i h

theorem scale_light (c : ℂ) (p : Light Q) : Light (imageOf (shear 0 c) Q) := by
  intro l
  have x : (l.comp (LinearMap.snd ℂ V V)).comp (shear 0 c) =
      c • (l.comp (LinearMap.snd ℂ V V)) := by
    apply LinearMap.ext
    intro w
    simp [shear_at]
  rw [image_at,x,map_smul,shear_at]
  simp only [zero_smul,zero_add,Prod.smul_snd,p l,smul_zero]

theorem Has.scale (m : Has F k y b) {c : ℂ} (nc : c ≠ 0) : Has F k y (c • b) := by
  obtain ⟨Z,n,h,l⟩ := m
  have w : Sol F k (y + (0:ℂ) • (c • b)) (c⁻¹ • (c • b)) Z := by
    rwa [zero_smul,add_zero,inv_smul_smul₀ nc]
  exact ⟨_,image_nonzero (shear_inj _ (inv_ne_zero nc)) n,w.shear,scale_light _ l⟩

end Turn

end Rank41.Extra

#print axioms Rank41.Extra.Turn.Sol.shear
#print axioms Rank41.Extra.Turn.Has.scale

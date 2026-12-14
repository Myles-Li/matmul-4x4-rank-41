import ExtraRotate

/-! # A nonzero relation must contain a quadratic column of weight two -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
namespace Turn

variable {F : Square ℂ (Fin 40)} {k : Key} {y : V} {Q : Tensor}

theorem absent (p : r.Normal b) (f : Four r b) (g : Guide r.F (key s) r.y b)
    (d : finrank ℂ (outsideQuads s b) = 1) : ¬ Has r.F (key s) r.y b := by
  rintro ⟨Q,n,h,w⟩
  have z (l : V →ₗ[ℂ] ℂ) : Q (projA l) = 0 ∧ Q (projB l) = 0 := by
    obtain ⟨a,c⟩ := cross_only p g h n w d l
    have e : (Q (projB l)).2 = 0 := w l
    have t (M : Mat4 →ₗ[ℂ] ℂ) (m : Q (dual r.y b M) = 0) :
        M (vecMulVec (Q (projA l)).2 r.y) = 0 ∧ M (vecMulVec (Q (projA l)).2 b) = 0 := by
      have x : dual r.y b M (Q (projA l)) = 0 := by rw [h.sym,m,map_zero]
      have y : dual r.y b M (Q (projB l)) = 0 := by rw [h.sym,m,map_zero]
      rw [dual_at,a,zero_vecMulVec,map_zero,zero_add] at x
      rw [dual_at,c,e,neg_vecMulVec,zero_vecMulVec,map_neg,map_zero,add_zero,neg_eq_zero] at y
      exact ⟨y,x⟩
    have A := t r.A h.left
    have N := t r.N h.right
    have v := f _ A.1 N.1 A.2 N.2
    exact ⟨Prod.ext a v,Prod.ext (c.trans (by rw [v,neg_zero];rfl)) e⟩
  apply n
  apply LinearMap.ext
  intro l
  have a : l = projA (l.comp (LinearMap.inl ℂ V V)) + projB (l.comp (LinearMap.inr ℂ V V)) := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change l (x,y) = l (x,0) + l (0,y)
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rw [a,map_add,(z _).1,(z _).2,add_zero,LinearMap.zero_apply]

theorem weight_two (p : r.Normal b) (f : Four r b) (g : Guide r.F (key s) r.y b)
    (d : finrank ℂ (outsideQuads s b) = 1) (two : r.I.card = 2)
    {Z : Extn.Quad} (h : Z ∈ outsideQuads s b)
    (v : ∀ l : V →ₗ[ℂ] ℂ, head (Z (l.comp head)) = 0) : Z = 0 := by
  by_contra n
  exact absent p f g d ⟨_,image_nonzero (in_inj p) n,ascend two h,v⟩

end Turn

end Rank41.Extra

#print axioms Rank41.Extra.Turn.weight_two

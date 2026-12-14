import TwvAlternating
import TwvProjection

/-! # Measuring the two projected columns -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial



theorem dim_sq (S : Submodule ℂ Mat4) : finrank ℂ (S.prod S) = 2 * finrank ℂ S := by
  let e : (S.prod S) ≃ₗ[ℂ] (S × S) :=
    { toFun := fun w => (⟨w.val.1,w.property.1⟩,⟨w.val.2,w.property.2⟩)
      invFun := fun w => ⟨(w.1.val,w.2.val),w.1.property,w.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq,finrank_prod,two_mul]

abbrev bothAt (x y : V) : ArraySpace →ₗ[ℂ] Mat4 × Mat4 := (evalMix x).prod (evalMix y)

def half (C D M : Mat4) : Two →ₗ[ℂ] Mat4 :=
  (LinearMap.fst ℂ ℂ ℂ).smulRight (M*C) + (LinearMap.snd ℂ ℂ ℂ).smulRight (M*D)

def face (C D M : Mat4) := (half C D M).prodMap (half C D M)

theorem face_eq (C D M : Mat4) (a b c d : ℂ) :
    face C D M ((a,b),(c,d)) = (a • (M*C)+b • (M*D),c • (M*C)+d • (M*D)) := rfl

theorem at_tile (C D M : Mat4) (s : PlaneRows) (x y : V) :
    bothAt x y (tile C D M s) = face C D M (hit x s,hit y s) :=
  Prod.ext (tile_eq _ _ _ _ _) (tile_eq _ _ _ _ _)

theorem face_cover {L : Submodule ℂ Mat4} {B : Submodule ℂ (Mat4 × Mat4)}
    {C D : Mat4} (h : ∀ M ∈ L, ∀ s, face C D M s ∈ B) :
    (panel L C D).prod (panel L C D) ≤ B := by
  have left : panel L C D ≤ B.comap (LinearMap.inl ℂ Mat4 Mat4) := by
    apply panel_hull
    · intro M hm
      change (M*C,(0 : Mat4)) ∈ B
      simpa [face_eq] using h M hm ((1,0),(0,0))
    · intro M hm
      change (M*D,(0 : Mat4)) ∈ B
      simpa [face_eq] using h M hm ((0,1),(0,0))
  have right : panel L C D ≤ B.comap (LinearMap.inr ℂ Mat4 Mat4) := by
    apply panel_hull
    · intro M hm
      change ((0 : Mat4),M*C) ∈ B
      simpa [face_eq] using h M hm ((0,0),(1,0))
    · intro M hm
      change ((0 : Mat4),M*D) ∈ B
      simpa [face_eq] using h M hm ((0,0),(0,1))
  rintro ⟨M,N⟩ ⟨hM,hN⟩
  have v : (M,0) + (0,N) ∈ B := B.add_mem (left hM) (right hN)
  simpa using v

theorem mixed_pair {L : Submodule ℂ Mat4} {R : Submodule ℂ PlaneRows}
    {C D : Mat4} (x y : V) :
    (mixed L R C D).map (bothAt x y) ≤ (panel L C D).prod (panel L C D) := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨M,hM,s,_,rfl⟩
  change bothAt x y (tile C D M s) ∈ (panel L C D).prod (panel L C D)
  rw [at_tile,hit_eq,hit_eq,face_eq]
  exact ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ (west _ _ hM))
    (Submodule.smul_mem _ _ (east _ _ hM)),
    Submodule.add_mem _ (Submodule.smul_mem _ _ (west _ _ hM))
    (Submodule.smul_mem _ _ (east _ _ hM))⟩

end Rank41.Twv

#print axioms Rank41.Twv.face_cover
#print axioms Rank41.Twv.mixed_pair

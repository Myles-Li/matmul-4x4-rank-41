import TwvBoth
import TwvEstimate

/-! # Combining the mixed and the projected contributions -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial



theorem compare_image {X Y : Type} [AddCommGroup X] [Module ℂ X] [Module.Finite ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {A B : Submodule ℂ X} (h : A ≤ B)
    (f : X →ₗ[ℂ] Y) :
    finrank ℂ A + finrank ℂ (B.map f) ≤ finrank ℂ B + finrank ℂ (A.map f) := by
  have k (S : Submodule ℂ X) :
      finrank ℂ (S.map f) + finrank ℂ (S ⊓ LinearMap.ker f : Submodule ℂ X) =
        finrank ℂ S := by
    have eq : S.map f = LinearMap.range (f.domRestrict S) := by
      ext v
      constructor
      · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
      · rintro ⟨x,rfl⟩; exact ⟨x.val,x.property,rfl⟩
    rw [eq]
    exact restrict_count S f
  have l := Submodule.finrank_mono (inf_le_inf h (le_refl (LinearMap.ker f)))
  have a := k A
  have b := k B
  omega

variable {L : Submodule ℂ Mat4} {C D : Mat4} {S : Submodule ℂ ArraySpace}
    {ρ : Mat4 →ₗ[ℂ] PlaneRows}

def Packed (L : Submodule ℂ Mat4) (C D : Mat4) (ρ : Mat4 →ₗ[ℂ] PlaneRows)
    (S : Submodule ℂ ArraySpace) :=
  ∀ M ∈ L, ∀ N ∈ L, tile C D M (ρ N) + tile C D N (ρ M) ∈ S

theorem projection_gain (h : Packed L C D ρ S)
    (d : 6 ≤ finrank ℂ (L.map ρ)) :
    ∃ x y, 2 * finrank ℂ (panel L C D) ≤ finrank ℂ (S.map (bothAt x y)) + 6 := by
  obtain ⟨x,y,s⟩ := hits_full d
  let R : L → Test := fun M => (hit x (ρ M.val),hit y (ρ M.val))
  have sur : Function.Surjective R := by
    intro z
    obtain ⟨⟨_,⟨M,hM,rfl⟩⟩,e⟩ := s z
    exact ⟨⟨M,hM⟩,e⟩
  have k (M N : L) : face C D M.val (R N) + face C D N.val (R M) ∈ S.map (bothAt x y) := by
    refine ⟨_,h _ M.property _ N.property,?_⟩
    rw [map_add,at_tile,at_tile]
  obtain ⟨B,le,all⟩ := alternating_loss R sur (fun M => face C D M.val) _ k
  have f := Submodule.finrank_mono (face_cover (L := L) (B := B)
    (C := C) (D := D) (fun M hM => all ⟨M,hM⟩))
  rw [dim_sq] at f
  exact ⟨x,y,f.trans le⟩

theorem gain (h : Packed L C D ρ S) (d : 6 ≤ finrank ℂ (L.map ρ))
    {W : Submodule ℂ Mat4} (sub : W ≤ L) (ker : W ≤ LinearMap.ker ρ) :
    finrank ℂ (mixed W (L.map ρ) C D) + 2 * finrank ℂ (panel L C D) ≤
      finrank ℂ S + 2 * finrank ℂ (panel W C D) + 6 := by
  have a : mixed W (L.map ρ) C D ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M,hM,_,⟨N,hN,rfl⟩,rfl⟩
    have z := h M (sub hM) N hN
    have eq : tile C D N (ρ M) = 0 := by
      apply LinearMap.ext
      intro x
      rw [tile_eq,show ρ M = 0 from ker hM,map_zero]
      simp
    rwa [eq,add_zero] at z
  obtain ⟨x,y,f⟩ := projection_gain h d
  have v := compare_image a (bothAt x y)
  have u := Submodule.finrank_mono (mixed_pair (L := W) (R := L.map ρ)
    (C := C) (D := D) x y)
  rw [dim_sq] at u
  omega

end Rank41.Twv

#print axioms Rank41.Twv.gain

import ExtraAscend

/-! # Three radial directions leave only a skew cross term -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
namespace Turn

variable {F : Square ℂ (Fin 40)} {k : Key} {y : V} {Q : Tensor}

abbrev projA (l : V →ₗ[ℂ] ℂ) := l.comp (LinearMap.fst ℂ V V)
abbrev projB (l : V →ₗ[ℂ] ℂ) := l.comp (LinearMap.snd ℂ V V)

theorem twist {t : ℂ} (m : Light Q) (l : V →ₗ[ℂ] ℂ) :
    let Z := imageOf (shear t 1) Q
    (Z (projB l - t • projA l)).2 = t • (Z (projB l - t • projA l)).1 := by
  have a : (projB l - t • projA l).comp (shear t 1) = projB l := by
    apply LinearMap.ext
    intro x
    change l (t • x.1 + (1:ℂ) • x.2) - t • l x.1 = l x.2
    rw [one_smul,map_add,map_smul,add_sub_cancel_left]
  dsimp only
  rw [image_at,a,shear_at]
  simp only [projB,m l,smul_zero,add_zero]

theorem rotating (p : r.Normal b) (g : Guide r.F (key s) r.y b)
    (h : Sol r.F (key s) r.y b Q) (n : Q ≠ 0) (w : Light Q)
    (d : finrank ℂ (outsideQuads s b) = 1) (l : V →ₗ[ℂ] ℂ) (t : ℂ) :
    (Q (projB l - t • projA l)).2 = t • (Q (projB l - t • projA l)).1 := by
  obtain ⟨W,v,e,u⟩ := g.through ⟨Q,n,h,w⟩ (r.y+t • b) ((1:ℂ) • b)
  obtain ⟨c,z⟩ := h.parallel e.shear p d (image_nonzero (shear_inj _ one_ne_zero) v)
  rw [z,LinearMap.smul_apply,Prod.smul_snd,Prod.smul_fst,twist u l,smul_comm]

theorem opposite {x z u : V} (a : -u = z - x) (c : u = -(z + x)) :
    x = 0 ∧ z = -u := by
  have e : (2:ℂ) • x = 0 := by
    rw [two_smul]
    have h : z - x = z + x := by rw [← a,c,neg_neg]
    calc x + x = (z+x) - (z-x) := by abel
         _ = 0 := by rw [h,sub_self]
  have v := (smul_eq_zero.mp e).resolve_left (two_ne_zero (α := ℂ))
  exact ⟨v,by rw [a,v,sub_zero]⟩

theorem cross_only (p : r.Normal b) (g : Guide r.F (key s) r.y b)
    (h : Sol r.F (key s) r.y b Q) (n : Q ≠ 0) (w : Light Q)
    (d : finrank ℂ (outsideQuads s b) = 1) (l : V →ₗ[ℂ] ℂ) :
    (Q (projA l)).1 = 0 ∧ (Q (projB l)).1 = -(Q (projA l)).2 := by
  have a := rotating p g h n w d l 1
  have c := rotating p g h n w d l (-1)
  have z : (Q (projB l)).2 = 0 := w l
  simp only [one_smul,neg_smul,sub_neg_eq_add,map_sub,map_add,Prod.snd_sub,Prod.fst_sub,
    Prod.snd_add,Prod.fst_add,z,zero_sub,zero_add] at a c
  exact opposite a c

end Turn

end Rank41.Extra

#print axioms Rank41.Extra.Turn.cross_only

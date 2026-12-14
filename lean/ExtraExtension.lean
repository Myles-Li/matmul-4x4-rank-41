import ExtraRim

/-! # Extending the product equations to both unconstrained slots -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

theorem Stage.regular (p : Stage s b B) (two : r.I.card = 2)
    (J : Finset (Fin 40)) (i : outside (place r s.block J)) (x : T) :
    r.F.right i (s.H b B x) = (r.F.right i B.val / r.F.left i r.X) * r.F.left i (r.panel b x) := by
  have v : i.val ∉ r.I := by
    rw [← Finset.eq_of_subset_of_card_le r.ij_subset (r.ij_size.symm ▸ two.le)]
    exact fun m => (Finset.mem_insert.mp m).elim i.property.1
      (fun e => i.property.2.1 (Finset.mem_singleton.mp e))
  have z : s.k i = 0 := not_ne_iff.mp (mt (s.in_block _).mpr i.property.2.2)
  have h := congrFun (s.H_eq p.pt.g p.m x) i.val
  rw [Pi.add_apply,Pi.smul_apply,z,smul_zero,add_zero,send_apply,scaled_shot p.pt.g,
    word_at,send_apply,mul_assoc] at h
  have k := mul_left_cancel₀ (r.active_nonzero i v) h
  change _ = r.F.right i B.val * read r (r.panel b x) i at k
  rw [k,read_at]
  ring

theorem complete_read (H : Mat4 →ₗ[ℂ] Mat4) (i : Fin 40) (d : ℂ)
    (on : ∀ x, r.F.right i (H (r.panel b x)) = d * r.F.left i (r.panel b x)) :
    ∃ a n : ℂ, ∀ y : V, (y = r.y ∨ y = b) → ∀ u : V,
      r.F.right i (H (vecMulVec u y)) =
        d * r.F.left i (vecMulVec u y) + a * r.A (vecMulVec u y) + n * r.N (vecMulVec u y) := by
  let f := (r.F.right i).comp H - d • r.F.left i
  refine ⟨f (vecMulVec r.d r.y),f (vecMulVec r.e r.y),?_⟩
  intro y hy u
  obtain ⟨x,h⟩ : ∃ x, r.panel b x = r.adjust (vecMulVec u y) := by
    rcases hy with hy|hy <;> subst y
    · exact radial_in r b u
    exact ⟨(u,0,0),by simp [panel_apply,surface_apply]⟩
  have z : f (r.panel b x) = 0 := sub_eq_zero.mpr (on x)
  rw [h,adjust_eq,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at z
  change r.F.right i (H (vecMulVec u y)) - d * r.F.left i (vecMulVec u y) -
    _ * _ - _ * _ = _ at z
  linear_combination z

end Rank41.Extra

#print axioms Rank41.Extra.Stage.regular
#print axioms Rank41.Extra.complete_read

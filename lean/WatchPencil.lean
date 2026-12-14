import TwinLost
import BinaryLoss

/-! # A projective line in the second motion -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


theorem dir_linear (u v : V) (t : ℂ) : r.dir (v - t • u) = r.dir v - t • r.dir u := by
  have m : r.move (v - t • u) = r.move v - t • r.move u := by
    change -(r.score (v - t • u) • r.d + r.scoreN (v - t • u) • r.e) =
      -(r.score v • r.d + r.scoreN v • r.e) - t • -(r.score u • r.d + r.scoreN u • r.e)
    rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_smul,sub_smul,
      mul_smul,mul_smul,smul_neg,smul_add]
    abel
  simp only [dir,tangent,m,sub_vecMulVec,smul_vecMulVec,vecMulVec_sub,vecMulVec_smul,smul_add]
  abel

theorem watch_linear (q u v : V) (t : ℂ) (x : r.Q) :
    r.shadowQ q (r.watchMove (v-t • u) x) =
      r.shadowQ q (r.watchMove v x) - t • r.shadowQ q (r.watchMove u x) := by
  obtain ⟨w,rfl⟩ := r.both.mkQ_surjective x
  have e : r.scale (r.dir (v-t • u)) w.val =
      r.scale (r.dir v) w.val - t • r.scale (r.dir u) w.val := by
    funext i
    simp only [dir_linear,scale_apply,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  change r.shadowQ q (r.watch (out r.F (r.scale (r.dir (v-t • u)) w.val))) = _
  rw [e,map_sub,map_smul,map_sub,map_smul,map_sub,map_smul]
  rfl

theorem shadow_shared {q : V} (a : r.RowNull q) (w : V) :
    LinearMap.range (r.shared q) ≤ LinearMap.ker ((r.shadowQ q).comp (r.watchMove w)) := by
  rintro _ ⟨B,rfl⟩
  change r.shadowQ q (r.watchMove w (r.shared q B)) = 0
  rw [r.commute_quiet a]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩

theorem small_missing {q : V} (g : r.Strong) (a : r.RowNull q) (u v : V)
    (size : finrank ℂ r.Q < finrank ℂ r.G) (small : finrank ℂ r.Q ≤ 4) :
    (∃ f, r.Lost q u f) ∨ ∃ t : ℂ, ∃ f, r.Lost q (v - t • u) f := by
  let Y := r.G ⧸ LinearMap.range (r.watchMove q)
  have b := r.twin_size g a
  have d := (r.watchMove q).finrank_range_add_finrank_ker
  have l := (LinearMap.range (r.watchMove q)).finrank_quotient_add_finrank
  change finrank ℂ Y + _ = _ at l
  have p : 0 < finrank ℂ Y := by omega
  have dim : finrank ℂ r.Q ≤ finrank ℂ (LinearMap.range (r.shared q)) + finrank ℂ Y := by omega
  rcases low_pencil (X := r.Q) (Y := Y) _ _ _ (r.shadow_shared a u)
    (r.shadow_shared a v) p dim with h | ⟨t,z,h⟩
  · left
    exact r.lost_of_small ((Nat.add_lt_add_right h _).trans_eq l)
  refine Or.inr ⟨t,r.lost_of_small ?_⟩
  let L := (r.shadowQ q).comp (r.watchMove (v - t • u))
  have ne : LinearMap.range L ≠ ⊤ := by
    intro top
    obtain ⟨x,hx⟩ := LinearMap.range_eq_top.mp top z
    apply h x
    apply sub_eq_iff_eq_add.mp
    exact (r.watch_linear q u v t x).symm.trans hx
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ne)
  rw [finrank_top] at lt
  exact (Nat.add_lt_add_right lt _).trans_eq l

end Rank41.Radial

#print axioms Rank41.Radial.small_missing

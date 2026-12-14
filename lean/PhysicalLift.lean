import MobileWords

/-! # The first variation of a physical lift -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


def splitWord : Words n →ₗ[ℂ] Mat4 :=
  ((send r.F r.X).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr r.xinj)).choose

theorem splitWord_eq (M : Mat4) : r.splitWord (send r.F r.X M) = M :=
  LinearMap.congr_fun ((send r.F r.X).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr r.xinj)).choose_spec M

theorem split_real {w : Words n} (h : w ∈ r.realWords) :
    vecMul r.y (r.splitWord w) = 0 ∧ send r.F r.X (r.splitWord w) = w := by
  obtain ⟨B,hB,rfl⟩ := h
  rw [splitWord_eq]
  exact ⟨hB,rfl⟩

def physical (b : V) (B : r.pairSpace) := r.splitWord.comp (r.shot b B)

variable {r} {b : V} {B : r.pairSpace}

theorem physical_at (h : r.family b B = 0) (u : T) :
    vecMul r.y (r.physical b B u) = 0 ∧
    send r.F r.X (r.physical b B u) = r.shot b B u := by
  apply r.split_real
  apply (Submodule.Quotient.mk_eq_zero r.realWords).mp
  change r.realWords.mkQ (r.shot b B u) = 0
  rw [shot_family,h,LinearMap.zero_apply]

theorem swap_rows (R : T → V) (h : ∀ t u : T, vecMulVec t.1 (R u) = vecMulVec u.1 (R t)) :
    ∀ t, R t = 0 := by
  let v : T := (Pi.single 0 1,0,0)
  let w : T := (Pi.single 1 1,0,0)
  have z : R v = 0 := by
    funext i
    have e := congrArg (fun M : Mat4 => M 1 i) (h w v)
    simpa [w,v,vecMulVec_apply] using e
  intro t
  have eq := h v t
  rw [z,vecMulVec_zero,vecMulVec_eq_zero] at eq
  exact eq.resolve_left (by simp [v])

theorem decoded_move (g : r.Covered) (h : r.family b B = 0)
    {c : V} {C : r.pairSpace}
    (k : ∀ u : T, r.shot b C u + send r.F (r.surface c u.1) B.val ∈ r.realWords)
    (u v : T) :
    r.decode (r.panel b v) (r.shot b C u) =
      -(vecMulVec v.1 (vecMul c (r.physical b B u)) + vecMulVec u.1 (vecMul c (r.physical b B v))) := by
  let H := r.physical b B
  let K := fun t => r.splitWord (r.shot b C t + send r.F (r.surface c t.1) B.val)
  have eq (t s : T) : r.decode (r.panel b s) (r.shot b C t) +
      vecMulVec t.1 (vecMul c (H s)) = vecMulVec s.1 (vecMul b (K t)) := by
    have q := r.decode_x (r.panel b s) (r.panel_off g _ _) (K t)
    rw [panel_mul _ _ _ _ (r.split_real (k t)).1,
      show send r.F r.X (K t) = _ from (r.split_real (k t)).2,map_add,decode_exchange,
      ← r.shot_apply b B s,← (physical_at h s).2,decode_x _ _ (r.surface_off g _ _),
      surface_mul _ _ _ _ (physical_at h s).1] at q
    exact q
  have sy (t s : T) : r.decode (r.panel b s) (r.shot b C t) =
      r.decode (r.panel b t) (r.shot b C s) := r.decode_exchange _ _ _
  have z := swap_rows (fun t => vecMul b (K t) + vecMul c (H t)) (by
    intro s t
    rw [vecMulVec_add,vecMulVec_add,← eq,← eq,sy]
    abel)
  have f := eq u v
  rw [eq_neg_of_add_eq_zero_left (z u),vecMulVec_neg] at f
  have t := eq_sub_of_add_eq f
  exact t.trans (by unfold H; abel)

end Rank41.Radial

#print axioms Rank41.Radial.decoded_move

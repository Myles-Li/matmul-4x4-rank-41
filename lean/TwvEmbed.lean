import TwvSpin
import TwvRaw

/-! # Embedding the local paired rows as legal coefficients -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}

namespace Frame
variable (t : Frame r)


def base : r.pairSpace →ₗ[ℂ] Datum n where
  toFun u := ((strip r).comp (t.liftL u), t.corr u)
  map_add' u v := by
    apply Prod.ext
    · change _ ∘ₗ t.liftL (u+v) = _ + _
      rw [map_add,LinearMap.comp_add]
    exact map_add t.corr u v
  map_smul' z u := by
    apply Prod.ext
    · apply LinearMap.ext
      intro a
      change strip r (t.lift a (z • u)) = z • strip r (t.lift a u)
      rw [map_smul,map_smul]
    exact map_smul t.corr z u

theorem base_fst (u : r.pairSpace) (a : V) : (t.base u).1 a = strip r (t.lift a u) := rfl

theorem base_snd (u : r.pairSpace) : (t.base u).2 = t.corr u := rfl

theorem base_decode (M : Mat4) (u : r.pairSpace) :
    decodeRow r.F M (t.base u) = t.coreRow M u := by
  rw [decodeRow,t.base_fst,t.base_snd,strip_raw,t.core_eq]

theorem base_inj : Function.Injective t.base := by
  intro u v e
  have h (x : V) : t.R (vecMulVec x r.y) u = t.R (vecMulVec x r.y) v := by
    rw [← t.core_y,← t.core_y,← t.base_decode,← t.base_decode,e]
  exact t.row_inj (Prod.ext (h r.x) (h r.p))

theorem base_legal (u : r.pairSpace) : Legal r.F r.i r.j (t.base u) := by
  refine ⟨fun _ => strip_active _,?_,?_,?_⟩
  · intro c x a
    rw [t.base_snd,t.corr_outer,t.corr_outer,t.res_swap]
  · intro c x
    simp only [t.base_snd,t.corr_outer,t.res_trace]
  intro M m a
  rw [t.base_fst,strip_raw,t.core_decode m,t.base_decode,t.base_snd]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.base_inj
#print axioms Rank41.Twv.Frame.base_legal

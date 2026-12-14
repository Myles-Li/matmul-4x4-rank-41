import TwinChart
import TightProjection
import RadialGraph
import Lower36

/-! # Complete blocks of paired inputs -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil RectangularCompletion

def readImages (F : Square ℂ (Fin n)) (i : Fin n) := cols (entries (F.right i))

def OpenReads := Outside (readImages r.F) r.y

theorem annihilator_ray {a b : V} (h : ∀ z : V, a ⬝ᵥ z = 0 → z ⬝ᵥ b = 0) :
    b ∈ ray a := by
  by_contra bad
  obtain ⟨z,m,e⟩ := separate_vec bad
  exact m (by rw [dotProduct_comm]; exact h _ (e _ (in_ray a)))

theorem inside_ray {A : Mat4} {H : Submodule ℂ V} (high : 2 ≤ finrank ℂ H)
    {y : V} (openY : y ∈ cols A → cols A = ⊤)
    (L : H →ₗ[ℂ] V) (inj : Function.Injective L)
    (m : ∀ w, A *ᵥ L w ∈ ray y) (u : H) : A *ᵥ L u = 0 := by
  by_contra bad
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (m u)
  have ne : c ≠ 0 := by intro e; rw [e,zero_smul] at hc; exact bad hc.symm
  have top := openY (((cols A).smul_mem_iff ne).mp (hc.symm ▸ cols_mem A (L u)))
  have j := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.mulVecLin) rfl).mpr (LinearMap.range_eq_top.mp top)
  have sub : LinearMap.range (A.mulVecLin.comp L) ≤ ray y := by
    rintro _ ⟨w,rfl⟩
    exact m w
  have d := (Submodule.finrank_mono sub).trans (dim_ray _)
  rw [LinearMap.finrank_range_of_inj (f := A.mulVecLin.comp L) (fun _ _ e => inj (j e))] at d
  omega

theorem no_block (o : r.OpenReads) (gr : r.Graph) (high : 2 ≤ finrank ℂ r.H) :
    finrank ℂ r.pairSpace < 3 * finrank ℂ r.H := by
  by_contra! full
  obtain ⟨Z,hZ⟩ := r.lift_exists gr
  have act (k : Fin n) (hk : k ∉ r.I) (z : V) (w : r.H) :
      r.F.left k r.X * r.F.right k (vecMulVec z (Z w)) =
      r.F.left k r.P * r.F.right k (vecMulVec z w.val) ↔
      z ⬝ᵥ (entries (r.F.right k) *ᵥ ((Z - r.ratio k • r.H.subtype) w)) = 0 := by
    change _ ↔ z ⬝ᵥ (entries (r.F.right k) *ᵥ (Z w - r.ratio k • w.val)) = 0
    rw [← read_outer,vecMulVec_sub,vecMulVec_smul,map_sub,map_smul,smul_eq_mul,sub_eq_zero]
    conv_rhs => rw [← mul_right_inj' (r.active_nonzero k hk),← mul_assoc,ratio,
      mul_div_cancel₀ _ (r.active_nonzero k hk)]
  have eq (w : r.H) : send r.F r.X (vecMulVec r.v (Z w)) =
      send r.F r.P (vecMulVec r.v w.val) := by
    funext k
    by_cases i : k ∈ r.I
    · rw [send_apply,send_apply,r.g.pure_respects r.pure k (r.silent _ i),r.silent _ i,
        zero_mul,zero_mul]
    apply (act k i _ w).mpr
    rw [inside_ray high (o k) _ (r.full_injective gr full Z hZ (r.ratio k)) ?_ w,dotProduct_zero]
    intro u
    apply annihilator_ray
    intro z hz
    apply (act k i z u).mp
    exact congrFun (r.outer_mate gr (r.block_mem full hz u) (hZ u)) k
  have ne : r.H ≠ ⊥ := by intro k; rw [k,finrank_bot] at high; omega
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have z := (r.pair_rows (eq ⟨w,hw⟩)).1
  rw [vecMul_vecMulVec,r.yv,one_smul] at z
  exact nw z

end Rank41.Radial

#print axioms Rank41.Radial.no_block

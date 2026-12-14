import PairGrid
import BlindColumns
import BinaryMap

/-! # A common column with a small support kernel -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


def Aligned (z : perp r.y) (u v : V) : Prop :=
  send r.F r.X (vecMulVec z.val v) = send r.F r.P (vecMulVec z.val u)

theorem cut_zero {z : perp r.y} {w : r.E} (c : r.cut z w = 0) :
    r.Aligned z w.val.1 w.val.2 := by
  rw [cut,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at c
  obtain ⟨B,hB⟩ := c
  let f := (dotLeft z.val).smulRight w
  have eq : r.pairedGrid B - f = 0 := by
    apply r.test_all
    · rw [LinearMap.sub_apply,r.grid_y]
      change 0 - (z.val ⬝ᵥ r.y) • w = 0
      rw [dotProduct_comm,show r.y ⬝ᵥ z.val = 0 from z.property,zero_smul,sub_zero]
    · intro i
      rw [LinearMap.sub_apply,sub_eq_zero]
      exact congrFun hB i
  have e (b : V) :
      (vecMul b B.val,vecMul b (r.mate B)) =
        (vecMul b (vecMulVec z.val w.val.1),vecMul b (vecMulVec z.val w.val.2)) := by
    rw [vecMul_vecMulVec,vecMul_vecMulVec,dotProduct_comm b z.val]
    have eb := LinearMap.congr_fun eq b
    rw [LinearMap.sub_apply,LinearMap.zero_apply,sub_eq_zero] at eb
    exact congrArg (fun u : r.E => u.val) eb
  have l : B.val = vecMulVec z.val w.val.1 :=
    Matrix.vecMul_injective (funext fun b => congrArg Prod.fst (e b))
  have p : r.mate B = vecMulVec z.val w.val.2 :=
    Matrix.vecMul_injective (funext fun b => congrArg Prod.snd (e b))
  unfold Aligned
  rw [← l,← p,r.mate_eq]

theorem first_ne {z : perp r.y} (nz : z ≠ 0) {w : r.E} (nw : w ≠ 0) (c : r.cut z w = 0) :
    w.val.1 ≠ 0 := by
  intro hu
  have a := r.cut_zero c
  unfold Aligned at a
  rw [hu,vecMulVec_zero,map_zero,← map_zero (send r.F r.X)] at a
  have hv := (vecMulVec_eq_zero.mp (r.xinj a)).resolve_left
    (fun h => nz (Subtype.ext h))
  exact nw (Subtype.ext (Prod.ext hu hv))

def HasColumn (k : ℕ) : Prop :=
  ∃ (z : perp r.y) (u v : V), z ≠ 0 ∧ u ≠ 0 ∧ r.Aligned z u v ∧
    finrank ℂ (unseen r.F (vecMulVec z.val u)) ≤ k

theorem column_of_cut {z : perp r.y} (nz : z ≠ 0) {w : r.E} (nw : w ≠ 0) (c : r.cut z w = 0)
    {t : ℕ} (good : ∀ S, z ∈ blind r.F r.y S → t ≤ finrank ℂ (blind r.F r.y S)) :
    r.HasColumn ((3-t)*4) := by
  have nu := r.first_ne nz nw c
  refine ⟨z,_,_,nz,nu,r.cut_zero c,?_⟩
  have ne := vecMulVec_ne_zero (show z.val ≠ 0 from fun h => nz (Subtype.ext h)) nu
  have a := blind_rank r.F r.y r.correct r.yv r.g.detects ne
  have b := good _ (blind_mem r.F r.y r.correct z nu)
  rw [perp_dim r.g.toFrame.right_ne] at a
  omega

theorem column_all (large : 2 * finrank ℂ r.E < finrank ℂ r.pairSpace) :
    r.HasColumn 0 := by
  obtain ⟨a,ha,g⟩ := choose_direction (blind r.F r.y) (perp_dim r.g.toFrame.right_ne)
  have u := r.dim_cokernel
  have ne : LinearMap.ker (r.cut a) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by omega)
  obtain ⟨w,c,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact r.column_of_cut ha nw c g

theorem column_plane (pos : 0 < finrank ℂ r.E)
    (large : 2 * finrank ℂ r.E ≤ finrank ℂ r.pairSpace) : r.HasColumn 4 := by
  obtain ⟨a,b,ha,g,t⟩ := choose_plane (blind r.F r.y) (perp_dim r.g.toFrame.right_ne)
  have u := r.dim_cokernel
  rcases singular_member (r.cut a) (r.cut b) pos (by omega) with ⟨w,nw,c⟩ | ⟨μ,w,nw,c⟩
  · exact r.column_of_cut ha nw c g
  · exact r.column_of_cut (t μ).1 nw (by rw [r.cut_sub,c,sub_self]) (t μ).2

end Rank41.Radial

#print axioms Rank41.Radial.column_all
#print axioms Rank41.Radial.column_plane

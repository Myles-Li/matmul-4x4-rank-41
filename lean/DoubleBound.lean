import DoubleView
import StrongRadial

/-! # A dimension bound from the two independent scores -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

theorem score_rows {u v : V} (d : Dual r.score r.scoreN u v) (s t : V) :
    ∃ B : r.U, vecMul u B.val = s ∧ vecMul v B.val = t := by
  let a := (entries r.A).transpose *ᵥ r.x
  let b := (entries r.N).transpose *ᵥ r.x
  have va (w : V) : w ⬝ᵥ a = r.score w := (dotProduct_comm w a).trans (read_outer' _ _ _).symm
  have vb (w : V) : w ⬝ᵥ b = r.scoreN w := (dotProduct_comm w b).trans (read_outer' _ _ _).symm
  let B := vecMulVec a s + vecMulVec b t
  have byRow (w : V) : vecMul w B = r.score w • s + r.scoreN w • t := by
    rw [show B = _ + _ from rfl,vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,va,vb]
  have hb : vecMul r.y B = 0 := by
    rw [byRow,show r.score r.y = 0 from r.g.ax,show r.scoreN r.y = 0 from r.g.nx,
      zero_smul,zero_smul,add_zero]
  exact ⟨⟨B,hb⟩,by rw [byRow,d.ad,d.nd,one_smul,zero_smul,add_zero],
    by rw [byRow,d.ae,d.ne,one_smul,zero_smul,zero_add]⟩

def watchBlock (u v : V) : r.Q × r.Q →ₗ[ℂ] r.G :=
  (r.watchMove u).coprod (-r.watchMove v)

theorem watch_onto {u v : V} (d : Dual r.score r.scoreN u v) :
    Function.Surjective (r.watchBlock u v) := by
  intro x
  obtain ⟨⟨s,t⟩,rfl⟩ := r.imageJ.mkQ_surjective x
  obtain ⟨B,hu,hv⟩ := r.score_rows d (-t) s
  refine ⟨(r.firstMove v B,r.firstMove u B),?_⟩
  change r.watchMove u (r.firstMove v B) + -r.watchMove v (r.firstMove u B) = _
  rw [← sub_eq_add_neg,watch_alternating,d.ad,d.ae,d.nd,d.ne,one_smul,one_smul,zero_smul,
    zero_smul,hu,hv]
  congr 1
  exact Prod.ext (sub_zero _) (by simp)

theorem double_bound (g : r.Strong) : finrank ℂ r.G ≤ 2 * finrank ℂ r.Q := by
  obtain ⟨u,v,d⟩ := g.row
  have q := LinearMap.finrank_le_finrank_of_surjective (r.watch_onto d)
  rw [finrank_prod,← two_mul] at q
  exact q

end Rank41.Radial

#print axioms Rank41.Radial.double_bound

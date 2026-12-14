import TightProjection
import RadialGraph

/-! # The dual row operator of a four-row graph -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

def RowAction (K : End ℂ V) := ∀ u v : V, (u,v) ∈ r.E → ∀ z : V, v ⬝ᵥ z = u ⬝ᵥ K z

theorem row_action (full : r.H = ⊤) (g : r.Graph) : ∃ K, r.RowAction K := by
  obtain ⟨Z,hZ⟩ := r.lift_exists g
  let L := Z.comp (LinearMap.id.codRestrict r.H (fun u => by rw [full]; trivial))
  have e (u : V) : (u,L u) ∈ r.E := hZ ⟨_,by rw [full]; trivial⟩
  refine ⟨(LinearMap.toMatrix' L).transpose.mulVecLin,fun u v h z => ?_⟩
  change v ⬝ᵥ z = u ⬝ᵥ (LinearMap.toMatrix' L).transpose *ᵥ z
  rw [dotProduct_mulVec,vecMul_transpose,LinearMap.toMatrix'_mulVec,g.unique h (e u)]

abbrev shiftEnd (K : End ℂ V) (c : ℂ) : End ℂ V := K - c • LinearMap.id

theorem action_large {K : End ℂ V} (h : r.RowAction K)
    (large : 7 ≤ finrank ℂ r.pairSpace) (c : ℂ) : 3 ≤ rk (shiftEnd K c) := by
  let L := shiftEnd K c
  let A := LinearMap.toMatrix' L
  have d : r.delta c ≤ LinearMap.range A.transpose.mulVecLin := by
    rintro _ ⟨⟨⟨u,v⟩,m⟩,rfl⟩
    refine ⟨u,?_⟩
    apply sub_eq_zero.mp
    apply dot_tests
    intro z
    change z ⬝ᵥ (A.transpose *ᵥ u - (v - c • u)) = 0
    rw [dotProduct_sub,dotProduct_mulVec,vecMul_transpose,show A *ᵥ z = L z from
      LinearMap.toMatrix'_mulVec _ _,dotProduct_sub,dotProduct_smul,dotProduct_comm z v,h u v m z]
    change (K z - c • z) ⬝ᵥ u - _ = 0
    rw [sub_dotProduct,smul_dotProduct,dotProduct_comm (K z),sub_self]
  have t := r.dim_delta c
  have l : finrank ℂ (r.delta c) ≤ A.transpose.rank := Submodule.finrank_mono d
  rw [Matrix.rank_transpose] at l
  have e : A.mulVecLin = L := LinearMap.ext fun z => LinearMap.toMatrix'_mulVec L z
  change _ ≤ finrank ℂ (LinearMap.range A.mulVecLin) at l
  rw [e] at l
  exact le_trans (show 3 ≤ finrank ℂ (r.delta c) by omega) l

theorem action_error (cov : r.Covered) (full : r.H = ⊤) {K : End ℂ V} (h : r.RowAction K)
    {i : Fin n} (hi : i ∉ r.I) :
    ∃ M ∈ r.J, ∀ z, M *ᵥ z = r.ratio i • (r.F.output i *ᵥ z) - r.F.output i *ᵥ (K z) := by
  let P := fun U W : Mat4 => ∃ M ∈ r.J, ∀ z, M *ᵥ z = W *ᵥ z - U *ᵥ (K z)
  have a : P (out r.F (Pi.single i 1)) (r.decode r.P (Pi.single i 1)) := by
    apply r.lift_full cov full P _ _ _ _ (r.off_single hi)
    · rintro A B C D ⟨M,m,e⟩ ⟨N,n,f⟩
      refine ⟨_,r.J.add_mem m n,fun z => ?_⟩
      rw [add_mulVec,e,f,add_mulVec,add_mulVec,add_sub_add_comm]
    · intro a u v p
      refine ⟨0,r.J.zero_mem,fun z => ?_⟩
      rw [zero_mulVec,outer_apply,outer_apply,h u v p z,sub_self]
    · intro M m
      exact ⟨M,m,fun z => by rw [zero_mulVec,sub_zero]⟩
  rw [(r.on_single i).1,(r.on_single i).2] at a
  obtain ⟨M,m,e⟩ := a
  exact ⟨M,m,fun z => by rw [e,smul_mulVec]⟩

end Rank41.Radial

#print axioms Rank41.Radial.action_error
#print axioms Rank41.Radial.action_large

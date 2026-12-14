import SlopeVertical

/-! # Coordinates for a vertical fiber of pure tensors -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


def pureMap (z : V) : Datum 40 →ₗ[ℂ] Tensor 40 where
  toFun u := rowTerm z u
  map_add' u v := LinearMap.ext fun a => by rw [rowTerm_eq,LinearMap.add_apply,rowTerm_eq,
    rowTerm_eq,smul_add]
  map_smul' c u := LinearMap.ext fun a => by rw [rowTerm_eq,LinearMap.smul_apply,
    rowTerm_eq,RingHom.id_apply,smul_comm]

structure Vertical (d : Chart t) where
  z : V
  norm : r.y ⬝ᵥ z = 1
  s : Datum 40
  w : Datum 40
  sx : s ∈ t.sliceSpace
  wx : w ∈ t.sliceSpace
  sf : signal 40 d.f s = z
  sj : signal 40 d.j s = 0
  wf : signal 40 d.f w = 0
  wj : signal 40 d.j w = z
  ps : rowTerm z s ∈ t.pool
  pw : rowTerm z w ∈ t.pool

theorem Chart.Vertical.normalized (h : d.Vertical) : Nonempty (Ten.Vertical d) := by
  obtain ⟨z,n,a,b,k,⟨u,m,p,q,l⟩,v,j,f,g,y⟩ := h
  let S := t.sliceSpace ⊓ t.pool.comap (pureMap z)
  have mu : u ∈ S := ⟨m,l⟩
  have mv : v ∈ S := ⟨j,y⟩
  let w := (b-a)⁻¹ • (v + (-1 : ℂ) • u)
  have e : w ∈ S := S.smul_mem _ (S.add_mem mv (S.smul_mem _ mu))
  have wf : signal 40 d.f w = 0 := by
    dsimp only [w]
    rw [map_smul,map_add,map_smul,f,p,neg_one_smul,add_neg_cancel,smul_zero]
  have wj : signal 40 d.j w = z := by
    dsimp only [w]
    rw [map_smul,map_add,map_smul,g,q,neg_one_smul,← sub_eq_add_neg,← sub_smul,
      inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm k))]
  have s := S.add_mem mu (S.smul_mem (-a) e)
  exact ⟨⟨z,n,_,w,s.1,e.1,by rw [map_add,map_smul,p,wf,smul_zero,add_zero],
    by rw [map_add,map_smul,q,wj,neg_smul,add_neg_cancel],wf,wj,s.2,e.2⟩⟩

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Vertical.normalized

import ExtnPeak

/-! # The starting fiber contains the plane kernel -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence

open Radial Motion Pencil Filter Topology
variable {n : ℕ} {r : Radial n} {b : V}


def divided (r : Radial n) : r.pairSpace →ₗ[ℂ] Words n :=
  LinearMap.pi fun i => (r.F.left i r.X)⁻¹ • ((r.F.right i).comp r.pairSpace.subtype)

theorem divided_x (B : r.pairSpace) (i : Fin n) (hi : i ∉ r.I) :
    r.F.left i r.X * divided r B i = r.F.right i B.val :=
  mul_inv_cancel_left₀ (r.active_nonzero i hi) _

theorem divided_p (B : r.pairSpace) (i : Fin n) (hi : i ∉ r.I) :
    r.F.left i r.P * divided r B i = r.F.right i (r.mate B) := by
  have q := congrFun (r.mate_eq B) i
  rw [send_apply,send_apply] at q
  apply mul_left_cancel₀ (r.active_nonzero i hi)
  rw [q,mul_left_comm,divided_x B i hi]

theorem divided_inj (r : Radial n) : Function.Injective (divided r) := by
  intro B C h
  apply Subtype.ext
  apply r.xinj
  funext i
  rw [send_apply,send_apply]
  by_cases hi : i ∈ r.I
  · rw [r.silent i hi,zero_mul,zero_mul]
  rw [← divided_x B i hi,← divided_x C i hi,h]

theorem entry_solution (B : r.pairSpace) (m : B ∈ r.onPlane b) :
    divided r B ∈ solutions r r.y b := by
  let w := divided r B
  let c (i : Fin n) := r.F.left i (vecMulVec r.d r.y) * w i
  let d (i : Fin n) := r.F.left i (vecMulVec r.e r.y) * w i
  have rows (v : V) : ∃ M : Mat4, vecMul r.y M = 0 ∧ vecMul b M = 0 ∧ ∀ i ∉ r.I,
      r.F.left i (vecMulVec v r.y) * w i = r.F.right i M +
       r.A (vecMulVec v r.y) * c i + r.N (vecMulVec v r.y) * d i := by
    obtain ⟨a,f,u,v,rfl⟩ := r.span4 v
    obtain ⟨l,j⟩ := r.pair_rows (r.mate_eq B)
    obtain ⟨l',j'⟩ := r.onPlane_iff.mp m
    refine ⟨a • B.val + f • r.mate B,by rw [vecMul_add,vecMul_smul,vecMul_smul,l,j,
      smul_zero,smul_zero,zero_add],by rw [vecMul_add,vecMul_smul,vecMul_smul,l',j',
      smul_zero,smul_zero,zero_add],?_⟩
    intro i hi
    have x : r.F.left i (vecMulVec r.x r.y) * w i = r.F.right i B.val := divided_x B i hi
    have p : r.F.left i (vecMulVec r.p r.y) * w i = r.F.right i (r.mate B) := divided_p B i hi
    simp only [add_vecMulVec,smul_vecMulVec,map_add,map_smul,r.g.ax,r.g.nx,r.pure.ap,r.pure.np,
      r.g.ad,r.g.ae,r.g.nd,r.g.ne,smul_eq_mul]
    unfold c d
    linear_combination a*x + f*p
  choose M k using fun s => rows (coordinate s)
  refine ⟨(w,c,d,M),model_iff.mpr ⟨?_,fun s => (k s).2.2,fun s => (k s).1,
    fun s => (k s).2.1⟩,rfl⟩
  intro i hi
  change (r.F.left i r.X)⁻¹ * r.F.right i B.val = 0
  rw [r.silent i hi,_root_.inv_zero,zero_mul]

theorem initial_pair_count (r : Radial n) (b : V) :
    finrank ℂ (r.onPlane b) ≤ finrank ℂ (solutions r r.y b) := by
  let L := ((divided r).domRestrict (r.onPlane b)).codRestrict (solutions r r.y b)
    (fun x => entry_solution x.val x.property)
  exact LinearMap.finrank_le_finrank_of_injective (f := L)
    (fun _ _ e => Subtype.ext (divided_inj r (congrArg Subtype.val e)))

end Rank41.Extn

#print axioms Rank41.Extn.initial_pair_count

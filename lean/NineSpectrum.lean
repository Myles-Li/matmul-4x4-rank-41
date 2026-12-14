import NineRoots

/-! # Three distinct roots are necessary on the invariant three-space -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}

namespace Eight
variable {K : End ℂ V}


namespace Data
variable (g : Data r)
include g

theorem three : finrank ℂ (ann r.W) = 3 := by
  have h := ann_dim r.W
  rw [g.vertical] at h
  omega

theorem large (k : Partial r K) (c : ℂ) :
    2 ≤ finrank ℂ ((ann r.W).map (shiftEnd K c)) := by
  have e : ann r.W ⊓ LinearMap.ker (shiftEnd K c) ≤ ann (r.delta c) := by
    rintro z ⟨u,v⟩
    have x : K z = c • z := sub_eq_zero.mp v
    apply ann_iff.mpr
    rintro _ ⟨⟨⟨a,b⟩,l⟩,rfl⟩
    change z ⬝ᵥ (b - c • a) = 0
    rw [dotProduct_comm,sub_dotProduct,smul_dotProduct,k a b l z u,x,dotProduct_smul,sub_self]
  have p := r.dim_delta c
  rw [g.size] at p
  have d := ann_dim (r.delta c)
  have m := Submodule.finrank_mono e
  have t := Twv.balance (ann r.W) (shiftEnd K c)
  rw [g.three] at t
  omega

theorem impossible : False := by
  obtain ⟨K,k⟩ := g.action
  let D := fun c => (ann r.W).map (shiftEnd K c)
  have l (c) : D c ≤ ann r.W := by
    rintro _ ⟨x,h,rfl⟩
    exact (ann r.W).sub_mem (g.stable k h) ((ann r.W).smul_mem c h)
  have st (c) (x) (h : x ∈ D c) : K x ∈ D c := by
    obtain ⟨u,n,rfl⟩ := h
    refine ⟨K u,g.stable k n,?_⟩
    change K (K u) - c • K u = K (K u - c • u)
    rw [map_sub,map_smul]
  have diff (a b : ℂ) (z : V) (hz : z ∈ D a) (nz : z ≠ 0) (e : K z = b • z) : a ≠ b := by
    rintro rfl
    have h := l _ hz
    obtain ⟨v,hv,q⟩ := hz
    exact g.no_chain k h hv nz e q
  obtain ⟨a,x,px,nx,u⟩ := root_in K _ (g.three.symm ▸ (by decide : 0 < 3)) (fun _ => g.stable k)
  obtain ⟨b,y,py,ny,v⟩ := root_in K (D a) ((by decide : 0 < 2).trans_le (g.large k a)) (st a)
  have h : 0 < finrank ℂ (D a ⊓ D b : Submodule ℂ V) := by
    have d := Submodule.finrank_sup_add_finrank_inf_eq (D a) (D b)
    have m := (Submodule.finrank_mono (sup_le (l a) (l b))).trans g.three.le
    have p : 2 ≤ finrank ℂ (D a) := g.large k a
    have q : 2 ≤ finrank ℂ (D b) := g.large k b
    omega
  obtain ⟨c,z,pz,nz,w⟩ := root_in K _ h (fun z hz => ⟨st _ z hz.1,st _ z hz.2⟩)
  obtain ⟨_,_,q⟩ := g.chosen.strong.row
  exact quadratic_two (diff _ _ _ py ny v) (diff _ _ _ pz.1 nz w) (diff _ _ _ pz.2 nz w)
    (g.root_formula k px q u nx) (g.root_formula k (l _ py) q v ny)
    (g.root_formula k (l _ pz.1) q w nz)

end Data

end Eight
end Rank41.Nine

#print axioms Rank41.Nine.Eight.Data.large
#print axioms Rank41.Nine.Eight.Data.impossible

import VerticalTwo

/-! # Variation of the mixed coefficients in every scalar direction -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

def columns (t : Twv.Frame r) (d : Chart t) := (rowColumn t d.f).prod (rowColumn t d.j)

theorem columns_inj (d : Chart t) : Function.Injective (columns t d) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := r.pairSpace)
  apply (injective_iff_map_eq_zero _).mpr
  intro u k
  have e : t.base u = 0 :=
    d.joint_faith d.joint (Chart.all_base u d.toSystem) (congrArg Prod.fst k) (congrArg Prod.snd k)
  exact t.base_inj (e.trans (map_zero _).symm)

theorem in_kernel (a : Two) : v.z ∈ LinearMap.ker (d.pencil a) := by
  apply LinearMap.mem_ker.mpr
  change d.signals.mkQ (a.1 • v.z,a.2 • v.z) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨_,t.sliceSpace.add_mem (t.sliceSpace.smul_mem a.1 v.sx)
    (t.sliceSpace.smul_mem a.2 v.wx),?_⟩
  apply Prod.ext
  · change signal 40 d.f (a.1 • v.s + a.2 • v.w) = a.1 • v.z
    rw [map_add,map_smul,map_smul,v.sf,v.wf,smul_zero,add_zero]
  change signal 40 d.j (a.1 • v.s + a.2 • v.w) = a.2 • v.z
  rw [map_add,map_smul,map_smul,v.sj,v.wj,smul_zero,zero_add]

theorem mixed_width (p : d.Intact) {a : Two} (n : a ≠ 0) :
    ∃ u ∈ v.space, columns t d u ∉ LinearMap.range (along V a) := by
  by_contra! k
  let S := LinearMap.ker (d.pencil a)
  have j : finrank ℂ S = 2 := by
    have l := (d.pencil a).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (p a n),finrank_top,d.relations_dim,dimV] at l
    unfold S
    omega
  have q : S ⊓ perp r.y < S := by
    refine lt_of_le_not_ge inf_le_left fun h => ?_
    have e : r.y ⬝ᵥ v.z = 0 := (h (v.in_kernel a)).2
    rw [v.norm] at e
    exact one_ne_zero e
  have l : v.space.map (columns t d) ≤ (S ⊓ perp r.y).map (along V a) := by
    rintro _ ⟨u,m,rfl⟩
    obtain ⟨z,h⟩ := k _ m
    refine ⟨z,⟨?_,?_⟩,h⟩
    · change d.signals.mkQ (along V a z) = 0
      rw [h]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,Chart.all_base u d.toSystem,rfl⟩
    have o : along V a ((r.y ⬝ᵥ z) • v.z) = 0 := by
      have g (c : ℂ) (f : TestForm) (b : c • z = rowColumn t f u) :
          c • ((r.y ⬝ᵥ z) • v.z) = 0 := by
        rw [smul_smul,← smul_eq_mul,← dotProduct_smul,b,column_orthogonal,zero_smul]
      exact Prod.ext (g _ d.f (congrArg Prod.fst h)) (g _ d.j (congrArg Prod.snd h))
    exact (smul_eq_zero.mp (along_inj n (o.trans (map_zero _).symm))).resolve_right
      (by intro e;have f := v.norm;rw [e,dotProduct_zero] at f;exact zero_ne_one f)
  have b := (Submodule.finrank_mono l).trans (Submodule.finrank_map_le _ _)
  rw [mono_dim _ (columns_inj d)] at b
  exact Nat.not_lt_of_ge (v.two.trans b)
    ((Submodule.finrank_lt_finrank_of_lt q).trans_eq j)

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.mixed_width

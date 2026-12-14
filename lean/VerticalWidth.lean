import VerticalCommon

/-! # Two independent columns cannot vanish on a nine-space -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


theorem too_wide {W : Submodule ℂ Mat4} (h : 9 ≤ finrank ℂ W)
    {z a b : V} (n : z ≠ 0) (k : z ⬝ᵥ b = 1) (l : a ⬝ᵥ b = 0)
    (u : ∀ M ∈ W, M *ᵥ z = 0) (v : ∀ M ∈ W, M *ᵥ a = 0) : a = 0 := by
  let D := ray z ⊔ ray a
  have j : W ≤ vanishOn D := by
    intro M p
    apply vanishOn_iff.mpr
    have e : D ≤ LinearMap.ker M.mulVecLin := sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (u M p))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (v M p))
    exact fun _ m => e m
  have b' : a ∈ ray z := by
    by_contra o
    have e : ray z < D := lt_of_le_not_ge le_sup_left fun q => o ((sup_le_iff.mp q).2 (in_ray _))
    have d := Submodule.finrank_lt_finrank_of_lt e
    rw [ray,finrank_span_singleton n] at d
    have q := vanishing_size (D := D) (le_antisymm (dim_plane z a) d)
    exact (by decide : ¬ 9 ≤ 8) (h.trans ((Submodule.finrank_mono j).trans q))
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp b'
  rw [smul_dotProduct,k,smul_eq_mul,mul_one] at l
  rw [l,zero_smul]

namespace Vertical
variable (v : Vertical d)

theorem residual_reads {u : r.pairSpace} {l : Words 40}
    (c : Carries r.F r.i r.j (v.mixed u) l) :
    Reads r v.z v.silent (v.residual u) l := by
  obtain ⟨x,h⟩ := ((t.pool_iff _).mp v.ps).1.2.2
  obtain ⟨y,k⟩ := ((t.pool_iff _).mp v.pw).1.2.2
  intro i M m n N p
  have a := first_iff.mp m.1.1.1
  have j : i ∉ r.I := fun q => n (t.cov _ a.1 a.2 _ (r.silent _ q))
  have e : ¬(i = r.i ∨ i = r.j) := fun a => j (r.ij_subset (by simpa using a))
  have z := v.reads h i M m.1.1 n M m.1.1
  have b := v.reads k i M m.1.1 n M m.1.1
  rw [LinearMap.mem_ker.mp m.1.2,vecMulVec_zero,map_zero] at z
  rw [LinearMap.mem_ker.mp m.2,vecMulVec_zero,map_zero] at b
  have w := congrFun (v.relation c h k p.1.1 p.1.2 p.2) i
  simp only [Pi.add_apply] at w
  change _ = ev _ _ _ _ i + r.F.left i _ * x i + r.F.left i _ * y i at w
  rw [ev,if_neg e,(mul_eq_zero.mp z).resolve_left n,(mul_eq_zero.mp b).resolve_left n,
    mul_zero,mul_zero,add_zero,add_zero] at w
  exact w

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.too_wide
#print axioms Rank41.Ten.Vertical.residual_reads

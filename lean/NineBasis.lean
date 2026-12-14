import NineSix

/-! # Coordinates adapted to the common normal -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


def expand (r s : Radial 40) : ℂ × ℂ × ℂ × ℂ →ₗ[ℂ] V where
  toFun z := z.1 • r.y + z.2.1 • axis0 r + z.2.2.1 • s.d + z.2.2.2 • s.e
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' a b := by simp [smul_add,smul_smul]

namespace Section
variable (d : Section r s t)
include d

theorem coordinates : Function.Bijective (expand r s) := by
  have onto : Function.Surjective (expand r s) := by
    obtain ⟨a,b,n,k⟩ := span_silent d.chart.toMirror d.silent
    intro c
    obtain ⟨u,v,j,l,rfl⟩ := s.span4 c
    refine ⟨(u-v/b*a,v/b,j,l),?_⟩
    change (u-v/b*a) • r.y + (v/b) • axis0 r + j • s.d + l • s.e = _
    rw [k,smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ n,sub_smul,d.chart.sx]
    abel
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_prod])).mpr onto,onto⟩

def coords (d : Section r s t) := (LinearEquiv.ofBijective _ d.coordinates).symm

theorem formula (c : V) :
    (d.coords c).1 • r.y + (d.coords c).2.1 • axis0 r + (d.coords c).2.2.1 • s.d +
      (d.coords c).2.2.2 • s.e = c :=
  (LinearEquiv.ofBijective _ d.coordinates).apply_symm_apply _

theorem coord_y : d.coords r.y = (1,0,0,0) := by
  apply d.coordinates.injective
  rw [show expand r s (d.coords r.y) = r.y from d.formula _]
  simp [expand]

theorem coord_d : d.coords s.d = (0,0,1,0) := by
  apply d.coordinates.injective
  rw [show expand r s (d.coords s.d) = s.d from d.formula _]
  simp [expand]

theorem coord_e : d.coords s.e = (0,0,0,1) := by
  apply d.coordinates.injective
  rw [show expand r s (d.coords s.e) = s.e from d.formula _]
  simp [expand]

theorem decompose {T : Tensor 40} (h : T ∈ layer t) (c : V) :
    T c = (d.coords c).1 • T r.y + (d.coords c).2.2.1 • T s.d + (d.coords c).2.2.2 • T s.e := by
  conv_lhs => rw [← d.formula c,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  rw [show T (axis0 r) = 0 from h.2,smul_zero,add_zero]

end Section

end Rank41.Nine

#print axioms Rank41.Nine.Section.coordinates
#print axioms Rank41.Nine.Section.decompose

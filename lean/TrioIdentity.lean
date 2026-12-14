import TrioDiagonal

/-! # The quadratic and cubic relations for a label on a selected group -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


theorem nonzero : a.f r.y ≠ 0 ∧ a.g r.y ≠ 0 := by
  have u {x : V} {c : ℂ} (n : x ≠ 0) (m : (x,c • x) ∈ center r h k) :
      (a.l₀.prod a.l₁) (responses r x r.y) ≠ 0 := by
    intro e
    have t := a.eigen_basis.1 (e.trans (map_zero _).symm)
    apply a.regular n m
    apply Prod.ext t
    change responses r (c • x) r.y = 0
    rw [show responses r (c • x) r.y = c • responses r x r.y by
      unfold responses;rw [smul_vecMulVec,map_smul,map_smul,Prod.smul_mk],t,smul_zero]
  exact ⟨fun z => u (fun m => a.nz₀ (by rw [m,dotProduct_zero])) a.root₀
    (Prod.ext z (a.crossed a.root₀ a.eig₁ a.diff.symm _)),
    fun z => u (fun m => a.nz₁ (by rw [m,dotProduct_zero])) a.root₁
      (Prod.ext (a.crossed a.root₁ a.eig₀ a.diff _) z)⟩

def tripleRead (i : Fin 5) (j : Fin 40) (b : V) : center r h k →ₗ[ℂ] ThreeValues :=
  let l := (LinearMap.fst ℂ Duo Duo).comp (sample r h k b)
  (a.l₀.comp l).prod ((a.l₁.comp l).prod
    ((evalCol (r.F.left j) b).comp (value r h k (a.t i))))

theorem identity (p : Augmented r.F r.y) (i : Fin 5) {j} (m : j ∈ r.cohort (a.t i)) (b : V) :
    a.f b * a.g b * evalRow (r.F.left j) (r.p - a.t i • r.x) b =
      a.g b * a.R b * ((a.t a.i₀ - a.t i) * evalRow (r.F.left j) a.z b) +
      a.f b * a.S b * ((a.t a.i₁ - a.t i) * evalRow (r.F.left j) a.w b) := by
  have d : rk (a.tripleRead i j b) ≤ 2 := by
    apply a.transfer p i m
    intro x e g
    have t : (sample r h k b x).1 = 0 := congrArg Prod.fst e
    exact Prod.ext (show a.l₀ (sample r h k b x).1 = 0 by rw [t,map_zero])
      (Prod.ext (show a.l₁ (sample r h k b x).1 = 0 by rw [t,map_zero]) g)
  apply three_minor d
  · refine ⟨⟨_,a.root₀⟩,Prod.ext rfl (Prod.ext (a.crossed a.root₀ a.eig₁ a.diff.symm b) ?_)⟩
    change r.F.left j (vecMulVec (a.t a.i₀ • a.z - a.t i • a.z) b) = _
    rw [← sub_smul,smul_vecMulVec,map_smul,smul_eq_mul]
    rfl
  · refine ⟨⟨_,a.root₁⟩,Prod.ext (a.crossed a.root₁ a.eig₀ a.diff b) (Prod.ext rfl ?_)⟩
    change r.F.left j (vecMulVec (a.t a.i₁ • a.w - a.t i • a.w) b) = _
    rw [← sub_smul,smul_vecMulVec,map_smul,smul_eq_mul]
    rfl
  exact ⟨a.point,rfl⟩

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.nonzero
#print axioms Rank41.Radial.Quint.Trio.identity

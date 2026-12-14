import TrioCubic

/-! # Vanishing of selected first readings on two pairs of row conditions -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


def activeSet := a.rest.biUnion (fun i => footprint r (a.basisTest i))

def chosenSet := a.activeSet ∪ r.I

def remaining := isolated (reflect r.F).transpose a.outerPlane a.chosenSet

theorem mem_remaining {M : Mat4} :
    M ∈ a.remaining ↔ M ∈ columnsIn a.outerPlane ∧ ∀ i ∈ a.chosenSet, r.F.left i M = 0 := by
  rw [remaining,isolated_iff]
  have eq (i) : (reflect r.F).transpose.right i M = r.F.left i M := by
    change r.F.left i M.transpose.transpose = _
    rw [transpose_transpose]
  simp only [eq]

theorem active_mem {j} (m : j ∈ a.activeSet) :
    ∃ i ∈ a.rest, j ∈ r.cohort (a.t i) := by
  obtain ⟨i,n,d⟩ := Finset.mem_biUnion.mp m
  exact ⟨i,n,within (a.single i) d⟩

theorem cubic (p : Augmented r.F r.y) (i : Fin 5) {j} (m : j ∈ r.cohort (a.t i)) :
    Cubic a.f a.g a.R a.S
      ((a.t a.i₀ - a.t i) • evalRow (r.F.left j) a.z)
      ((a.t a.i₁ - a.t i) • evalRow (r.F.left j) a.w)
      (evalRow (r.F.left j) (r.p - a.t i • r.x)) :=
  ⟨a.identity p i m⟩

theorem keeps₀ (p : Augmented r.F r.y) {x : V} (m : a.f x = 0)
    (d : LinearMap.ker a.f ≤ LinearMap.ker a.g → a.S x = 0) :
    vecMulVec a.z x ∈ a.remaining := by
  refine a.mem_remaining.mpr ⟨outer_columns (Submodule.mem_sup_left (in_ray _)) _,fun j u => ?_⟩
  rcases Finset.mem_union.mp u with u|u
  · obtain ⟨i,n,b⟩ := a.active_mem u
    have k := (a.cubic p i b).restrict a.nonzero.1 a.nonzero.2 a.base.1 a.base.2 a.full m d
    exact (smul_eq_zero.mp k).resolve_left
      (sub_ne_zero.mpr (a.distinct.ne (Ne.symm (a.rest_mem.mp n).1)))
  have z : responses r a.z x = 0 := a.eigen_basis.1 ((show (a.l₀.prod a.l₁)
      (responses r a.z x) = 0 from Prod.ext m (a.crossed a.root₀ a.eig₁ a.diff.symm x)).trans
        (map_zero _).symm)
  exact a.front.cov _ (congrArg Prod.fst z) (congrArg Prod.snd z) j (r.silent j u)

theorem keeps₁ (p : Augmented r.F r.y) {x : V} (m : a.g x = 0)
    (d : LinearMap.ker a.g ≤ LinearMap.ker a.f → a.R x = 0) :
    vecMulVec a.w x ∈ a.remaining := by
  refine a.mem_remaining.mpr ⟨outer_columns (Submodule.mem_sup_right (in_ray _)) _,fun j u => ?_⟩
  rcases Finset.mem_union.mp u with u|u
  · obtain ⟨i,n,b⟩ := a.active_mem u
    have t : Function.Surjective (a.S.prod a.R) := by
      rintro ⟨c,d⟩
      obtain ⟨x,q⟩ := a.full (d,c)
      exact ⟨x,Prod.ext (congrArg Prod.snd q) (congrArg Prod.fst q)⟩
    have k := (a.cubic p i b).swap.restrict a.nonzero.2 a.nonzero.1 a.base.2 a.base.1 t m d
    exact (smul_eq_zero.mp k).resolve_left
      (sub_ne_zero.mpr (a.distinct.ne (Ne.symm (a.rest_mem.mp n).2)))
  have z : responses r a.w x = 0 := a.eigen_basis.1 ((show (a.l₀.prod a.l₁)
      (responses r a.w x) = 0 from Prod.ext (a.crossed a.root₁ a.eig₀ a.diff x) m).trans
        (map_zero _).symm)
  exact a.front.cov _ (congrArg Prod.fst z) (congrArg Prod.snd z) j (r.silent j u)

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.mem_remaining
#print axioms Rank41.Radial.Quint.Trio.keeps₀
#print axioms Rank41.Radial.Quint.Trio.keeps₁

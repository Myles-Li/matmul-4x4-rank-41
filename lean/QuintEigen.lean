import QuintAction

/-! # Each left eigenvalue yields a rank-two member of the pencil -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


variable {h k : V} {t : ℂ} {l : Duo →ₗ[ℂ] ℂ} {L : End ℂ Duo}

def Eigen (L : End ℂ Duo) (l : Duo →ₗ[ℂ] ℂ) (t : ℂ) :=
  l ≠ 0 ∧ ∀ w, l (L w) = t * l w

theorem Acts.annihilates (d : Acts r h k L) (e : Eigen L l t) :
    LinearMap.range (value r h k t) ≤ LinearMap.ker (pencil r l).transpose.mulVecLin := by
  rintro _ ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply dot_tests
  intro z
  rw [dotProduct_comm,mulVecLin_apply,value_eq,mulVec_sub,mulVec_smul,sub_dotProduct,
    smul_dotProduct,pencil_eq,pencil_eq,← d x,e.2,smul_eq_mul,sub_self]

namespace Five
variable (a : Five r s h k)
include a

theorem value_lower (t : ℂ) : 2 ≤ rk (value r h k t) := by
  by_cases b : Root r h k t
  · obtain ⟨z,n,m⟩ := b
    obtain ⟨i,u⟩ := a.active n
    have y := a.at_index m u
    let K := LinearMap.ker (value r h k t)
    let f := ((dotLeft (a.u i)).comp
      ((LinearMap.fst ℂ V V).domRestrict (center r h k))).domRestrict K
    have j : Function.Injective f := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x e
      have p : x.val.val.2 = t • x.val.val.1 := sub_eq_zero.mp x.property
      have w : x.val.val.1 = 0 := by
        apply a.separates
        intro o
        by_contra bad
        have q : (x.val.val.1,t • x.val.val.1) ∈ center r h k := by
          rw [← p];exact x.val.property
        have eq := a.distinct ((a.at_index q bad).symm.trans y)
        subst o
        exact bad e
      rw [w,smul_zero] at p
      exact Subtype.ext (Subtype.ext (Prod.ext w p))
    have g := LinearMap.finrank_le_finrank_of_injective j
    rw [finrank_self] at g
    have q := (value r h k t).finrank_range_add_finrank_ker
    rw [a.dimension] at q
    change rk (value r h k t) + finrank ℂ K = _ at q
    exact (show ∀ x y : ℕ, x+y = 3 → y ≤ 1 → 2 ≤ x by intros;omega) _ _ q g
  rw [rk,LinearMap.finrank_range_of_inj (not_not.mp (root_iff.not.mp b)),a.dimension]
  decide

theorem rank_two (d : Acts r h k L) (e : Eigen L l t) :
    (pencil r l).rank = 2 ∧ Root r h k t ∧
      LinearMap.range (value r h k t) = LinearMap.ker (pencil r l).transpose.mulVecLin := by
  have b := ker_dim (pencil r l).transpose
  rw [Matrix.rank_transpose] at b
  change (pencil r l).rank + finrank ℂ (LinearMap.ker (pencil r l).transpose.mulVecLin) = 4 at b
  have p := a.pencil_rank e.1
  have w := a.value_lower t
  have q := Submodule.finrank_mono (d.annihilates e)
  unfold rk at w
  have aux (x y z : ℕ) (m : x+y = 4) (u : 2 ≤ x) (v : 2 ≤ z) (t : z ≤ y) :
      x = 2 ∧ y ≤ z ∧ z = 2 := by omega
  obtain ⟨m,u,v⟩ := aux _ _ _ b p w q
  refine ⟨m,?_,Submodule.eq_of_le_of_finrank_le (d.annihilates e) u⟩
  apply root_iff.mpr
  intro j
  rw [LinearMap.finrank_range_of_inj j,a.dimension] at v
  contradiction

end Five

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Five.value_lower
#print axioms Rank41.Radial.Quint.Five.rank_two

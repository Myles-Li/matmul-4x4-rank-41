import HorizontalShort

/-! # Equality forces the kernel of the output map into a single word image -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


variable {ι : Type} [Fintype ι] {G : Square ℂ ι} {x y : V}

theorem tight (p : Restriction.Point G D W x y) (c : CorrectOn G W)
    (m : finrank ℂ D = 2) (a : 12 ≤ rk (out G)) (u : Fintype.card ι ≤ 16) :
    LinearMap.ker (Xword G x y) = vanishOn D ∧
    LinearMap.ker (out G) ≤ LinearMap.range (Xword G x y) := by
  have j : LinearMap.ker (Xword G x y) ≤ vanishOn D :=
    fun _ h => vanishOn_iff.mpr (fun _ e => p.hits c h e)
  have l := word_budget p c
  have b := (Xword G x y).finrank_range_add_finrank_ker
  rw [dimM] at b
  change rk (Xword G x y) + _ = _ at b
  have z := vanishing_size (D := D) m
  have k := (Submodule.finrank_mono j).trans z
  refine ⟨Submodule.eq_of_le_of_finrank_le j (z.trans (by omega)),?_⟩
  have q : LinearMap.range (obstacle G x y) = ⊥ := Submodule.finrank_eq_zero.mp
    (show rk (obstacle G x y) = 0 by omega)
  intro w h
  apply (Submodule.Quotient.mk_eq_zero _).mp
  have v : obstacle G x y ⟨w,h⟩ ∈ LinearMap.range (obstacle G x y) := ⟨_,rfl⟩
  rw [q,Submodule.mem_bot] at v
  exact v

theorem kills (p : Restriction.Point G D W x y) (c : CorrectOn G W)
    (m : finrank ℂ D = 2) (a : 12 ≤ rk (out G)) (u : Fintype.card ι ≤ 16)
    (col : W ≤ columnsIn D) {M A : Mat4} (h : M ∈ vanishOn D) (k : A ∈ W) :
    send G M A = 0 := by
  obtain ⟨e,g⟩ := tight p c m a u
  have v : send G M A ∈ LinearMap.ker (out G) := by
    rw [LinearMap.mem_ker]
    exact (c A k M).trans (annihilate_columns D M (vanishOn_iff.mp h) A (col k))
  obtain ⟨N,f⟩ := g v
  have z := LinearMap.mem_ker.mp (e.ge h)
  funext i
  rw [send_apply,Pi.zero_apply]
  rcases mul_eq_zero.mp (show G.left i M * G.right i (vecMulVec x y) = 0 from congrFun z i)
    with o|o
  · rw [o,zero_mul]
  exact (congrFun f i).symm.trans (mul_eq_zero.mpr (Or.inr o))

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.tight
#print axioms Rank41.Ten.Horizontal.kills

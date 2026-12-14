import LiftPairRange

/-! # A six-dimensional input on a fixed row plane needs more than twenty original outputs -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


variable {ι : Type} [Fintype ι] {G : Square ℂ ι}
  {D : Submodule ℂ V} {T : Submodule ℂ Mat4}

theorem forced_zero (h : CorrectOn G T) (n : Fintype.card ι ≤ 20)
    (d : finrank ℂ D = 2) (col : T ≤ columnsIn D) (l : 6 ≤ finrank ℂ T)
    (B : Mat4) (k : B ∈ columnsIn (ann D)) (i : ι) :
    G.left i B.transpose = 0 := by
  by_contra z
  let u : ℂ →ₗ[ℂ] Mat4 := (LinearMap.id : End ℂ ℂ).smulRight B.transpose
  have a (c : ℂ) (M : Mat4) (p : M ∈ T) : u c * M = 0 := by
    change (c • B.transpose) * M = 0
    rw [Matrix.smul_mul,inner_zero k (col p),smul_zero]
  have b (c : ℂ) (e : ∀ j, G.left j (u c) = 0) : c = 0 := by
    have f : G.left i (c • B.transpose) = 0 := e i
    rw [map_smul,smul_eq_mul] at f
    exact (mul_eq_zero.mp f).resolve_right z
  obtain ⟨q,R,e,c,_⟩ := cancel h u a b
  have v := (plane_costs c d col).1.2.2.2.1 l
  rw [Fintype.card_fin] at v
  rw [finrank_self] at e
  omega

theorem row_plane_cost {F : Square ℂ (Fin 40)} (h : Correct F)
    (e : Inherited F G) (c : CorrectOn G T) (d : finrank ℂ D = 2)
    (l : T.map trMat ≤ columnsIn D) (a : 6 ≤ finrank ℂ T) : 21 ≤ Fintype.card ι := by
  by_contra! sm
  have w := flip_input c
  have b : 6 ≤ finrank ℂ (T.map trMat) := by
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
      (show Function.Injective (trMat.domRestrict T) from
        fun _ _ p => Subtype.ext (transpose_injective p))]
    exact a
  have m := (plane_costs w d l).1.2.2.2.1 b
  obtain ⟨j,hj⟩ := e
  let s := Finset.univ.map j
  let P := reflect F.transpose
  have p : Correct P := reflect_correct _ (transpose_correct h)
  have k := (Cub.projection_bound p (by decide)
    (show finrank ℂ (ann D) = 2 by have := ann_dim D;omega) s).1 (by simp [s];omega)
  have y : visible P (ann D) s = 0 := by
    apply LinearMap.ext
    intro B
    funext i
    obtain ⟨q,_,eq⟩ := Finset.mem_map.mp i.property
    change P.right i.val B.val = 0
    rw [← eq]
    have v := forced_zero w (Nat.le_of_lt_succ sm) d l b B.val B.property q
    change pairing (G.output q).transpose B.val.transpose.transpose = 0 at v
    rw [transpose_transpose,hj] at v
    exact v
  rw [rk,y,LinearMap.range_zero,finrank_bot] at k
  contradiction

end Rank41.Ten

#print axioms Rank41.Ten.row_plane_cost

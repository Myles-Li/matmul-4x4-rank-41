import TwvAlternatives
import TwelveChart

/-! # The column support of first inputs seen on at most eight labels -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


def localOut (r : Radial 40) (S : Finset (Fin 40)) :=
  LinearMap.range ((out r.F).domRestrict (supportedOff Sᶜ))

def localCols (r : Radial 40) (S : Finset (Fin 40)) : Submodule ℂ V where
  carrier := {x | ∀ v, vecMulVec x v ∈ localOut r S}
  zero_mem' v := by rw [zero_vecMulVec]; exact Submodule.zero_mem _
  add_mem' {x y} hx hy v := by rw [add_vecMulVec]; exact Submodule.add_mem _ (hx v) (hy v)
  smul_mem' a x hx v := by rw [smul_vecMulVec]; exact Submodule.smul_mem _ _ (hx v)

theorem local_bound (r : Radial 40) {S : Finset (Fin 40)} (h : S.card ≤ 8) :
    finrank ℂ (localCols r S) ≤ 2 := by
  have l : columnsIn (localCols r S) ≤ localOut r S := by
    intro B m
    rw [Poles.sum_columns B]
    exact Submodule.sum_mem _ (fun i _ => m _ _)
  have v := Submodule.finrank_mono l
  rw [columns_dim] at v
  have b := off_bound r.F Sᶜ
  rw [Fintype.card_fin] at b
  have f := S.card_compl_add_card
  rw [Fintype.card_fin] at f
  exact (show ∀ a b c d e : ℕ, 4*a ≤ b → c+b+d=40 → c+e=40 → e≤8 → a≤2 by
    intros; omega) _ _ _ _ _ v b f h

theorem local_mem {S : Finset (Fin 40)} {M : Mat4} (h : ∀ i ∉ S, r.F.left i M = 0) :
    M ∈ columnsIn (localCols r S) := by
  intro v w
  have m : send r.F M (vecMulVec v w) ∈ supportedOff Sᶜ :=
    (Rank41.off_iff _ _).mpr (fun i k => by
      rw [send_apply,h i (Finset.mem_compl.mp k),zero_mul])
  exact ⟨⟨_,m⟩,(recover r.F r.correct M _).trans (mul_vecMulVec _ _ _)⟩

end Rank41.Twv

#print axioms Rank41.Twv.local_bound
#print axioms Rank41.Twv.local_mem

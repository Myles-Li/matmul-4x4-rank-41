import ColSaturation
import SysRows
import TwvSingle

/-! # Costs for the two complementary restrictions -/

noncomputable section
namespace Rank41.Column
open Module Matrix Rank41.Incidence

open Restriction Pencil Radial

open CoefficientRankSum RectangularCompletion
open Rank41.Cub
variable {F : Square ℂ (Fin 40)} {z h : V} {s : Finset (Fin 40)} {K : Submodule ℂ Mat4}


theorem turn_left (F : Square ℂ (Fin 40)) (i : Fin 40) (M : Mat4) :
    (turn F).left i M = F.right i M := by
  change pairing (entries (F.right i)).transpose M.transpose = _
  apply Eq.trans _ (LinearMap.congr_fun (pairing_entries (F.right i)) M)
  change (∑ j, ∑ k, entries (F.right i) k j * M k j) = ∑ k, ∑ j, entries (F.right i) k j * M k j
  exact Finset.sum_comm

structure Cut (F : Square ℂ (Fin 40)) (K : Submodule ℂ Mat4) (s : Finset (Fin 40))
    (z : V) : Prop where
  correct : Correct F
  nz : z ≠ 0
  large : 9 ≤ finrank ℂ K
  kill : ∀ M ∈ K, M *ᵥ z = 0
  silent : ∀ M ∈ K, ∀ i ∈ s, F.left i M = 0

theorem input_price (k : Cut F K s z) :
    s.card ≤ 12 ∧ (10 ≤ finrank ℂ K → s.card ≤ 9) := by
  have sub : K.map trMat ≤ isolated F.transpose (perp z) s := by
    rintro _ ⟨M,b,rfl⟩
    apply (isolated_iff _ _ _ _).mpr
    constructor
    · intro a
      change z ⬝ᵥ (M.transpose *ᵥ a) = 0
      rw [mulVec_transpose,dotProduct_comm,← dotProduct_mulVec,k.kill _ b,dotProduct_zero]
    intro i hi
    exact k.silent M b i hi
  have l := Submodule.finrank_mono sub
  rw [tr_dim] at l
  let D := directions F.transpose s z
  have low : finrank ℂ D ≤ 1 := by
    by_contra! big
    have g : ∀ M ∈ K, ∀ v ∈ D, send F M (vecMulVec z v) = 0 := by
      intro M m v p
      funext i
      rw [send_apply,Pi.zero_apply]
      by_cases hi : i ∈ s
      · rw [k.silent M m i hi,zero_mul]
      have e : F.right i (trMat (vecMulVec v z)) = 0 := p i hi
      rw [tr_outer] at e
      rw [e,mul_zero]
    have := physical_rows k.correct (by simp) k.nz big g
    have := k.large
    omega
  obtain ⟨u,G,q,c,_⟩ := crop (transpose_correct k.correct) (perp z) s
  have dim := perp_dim k.nz
  have o := isolated_dim F.transpose.transpose (ann (perp z)) sᶜ
  have a := ann_dim (perp z)
  have w : finrank ℂ (isolated F.transpose.transpose (ann (perp z)) sᶜ) = finrank ℂ D :=
    directions_dim F.transpose s k.nz
  have t := nine_cost c dim (iso_le _ _ _) (k.large.trans l)
  have v := ten_cost c dim (iso_le _ _ _)
  rw [Fintype.card_fin] at t v
  have y := s.card_compl_add_card
  rw [Fintype.card_fin] at y
  rw [dim] at a
  omega

theorem Cut.one (k : Cut F K s z) (hh : h ≠ 0) :
    directions (turn F) s h ≤ ray z := by
  let D := directions (turn F) s h ⊔ ray z
  have sub : K.map trMat ≤ columnsIn (ann D) := by
    rintro _ ⟨M,m,rfl⟩
    apply (Restriction.off_iff D M).mpr
    intro u hu
    obtain ⟨x,hx,_,hy,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have w : send F M (vecMulVec x h) = 0 := by
      funext i
      rw [send_apply,Pi.zero_apply]
      by_cases e : i ∈ s
      · rw [k.silent _ m _ e,zero_mul]
      rw [← turn_left,hx _ e,mul_zero]
    have v := recover F k.correct M (vecMulVec x h)
    rw [w,map_zero,mul_vecMulVec,eq_comm,vecMulVec_eq_zero] at v
    rw [mulVec_add,mulVec_smul,k.kill M m,smul_zero,add_zero]
    exact v.resolve_right hh
  have a := Submodule.finrank_mono sub
  rw [tr_dim,columns_dim] at a
  have q := ann_dim D
  have p := k.large
  have eq : ray z = D :=
    Submodule.eq_of_le_of_finrank_le le_sup_right (by rw [finrank_span_singleton k.nz];omega)
  exact le_trans le_sup_left eq.ge

end Rank41.Column

#print axioms Rank41.Column.input_price
#print axioms Rank41.Column.Cut.one

import MinorBroad
import MinorAttach
import ColPrice

/-! # Six labels on one row detect every opposing direction -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter

open Pencil Restriction CoefficientRankSum RectangularCompletion
variable {F : Square ℂ (Fin 40)} {D : Submodule ℂ V} {s : Finset (Fin 40)} {z y : V}


open Poles
theorem row_large (c : Correct F) {v : V} (nv : v ≠ 0)
    (a : ∀ i ∈ s, ∀ b, axisMap F i b ∈ ray v) (m : 6 ≤ s.card) :
    1 ≤ finrank ℂ (Cub.directions (spin F) s v) := by
  obtain ⟨u,G,q,k,_⟩ := crop (spin_correct c) (perp v) s
  have d := perp_dim nv
  have e : visible (spin F) (perp v) s = 0 :=
    LinearMap.ext fun A => funext fun i => on_fixed_row (a i i.property) A.property
  have l := isolated_dim (spin F) (perp v) s
  rw [d,e,rk,LinearMap.range_zero,finrank_bot] at l
  have t := twelve_cost k d (iso_le _ _ _) (by omega)
  rw [Fintype.card_fin] at t
  have o := isolated_dim (spin F).transpose (ann (perp v)) sᶜ
  have b := ann_dim (perp v)
  rw [d] at b
  rw [show finrank ℂ (ann (perp v)) = 1 by omega] at o
  change _ + finrank ℂ (other (spin F) (perp v) s) = _ at o
  rw [Cub.directions_dim _ _ nv] at o
  have y := s.card_compl_add_card
  rw [Fintype.card_fin] at y
  omega

theorem pays_row (c : Correct F) {v : V} (nv : v ≠ 0)
    (a : ∀ i ∈ s, ∀ b, axisMap F i b ∈ ray v)
    (d : finrank ℂ D = 2) {U : Submodule ℂ (Words 40)} (du : finrank ℂ U ≤ 1)
    (sub : ∀ b ∈ D, LinearMap.range (Cub.reads F s b) ≤ U) : s.card ≤ 5 := by
  by_contra! m
  have u := row_large c nv a m
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Cub.directions (spin F) s v ≠ ⊥ from fun e => by rw [e,finrank_bot] at u; contradiction)
  obtain ⟨w,hw⟩ := normalized_dot nv
  let L := ((Cub.reads F s).flip w).domRestrict D
  have cap : rk L ≤ 1 :=
    (Submodule.finrank_mono (show LinearMap.range L ≤ U from by
      rintro _ ⟨t,rfl⟩
      exact sub _ t.property ⟨w,rfl⟩)).trans du
  obtain ⟨z,k,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.ker L ≠ ⊥ from fun e => by
      have p : rk L = 2 := (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp e)).trans d
      omega)
  have t : send (spin F) (vecMulVec x v) (vecMulVec w z.val) = 0 := by
    funext i
    rw [send_apply]
    by_cases hi : i ∈ s
    · rw [← transpose_vecMulVec z.val w,spin_right,test_zero.mp
        (show Cub.reads F s z.val w = 0 from k) i hi,mul_zero]
      rfl
    rw [hx i hi,zero_mul]
    rfl
  have q := recover _ (spin_correct c) (vecMulVec x v) (vecMulVec w z.val)
  rw [t,map_zero,vecMulVec_mul,vecMul_vecMulVec,hw,one_smul,eq_comm,vecMulVec_eq_zero] at q
  exact nz (Subtype.ext (q.resolve_left nx))


theorem one_price (c : Correct F) (p : Sharp F z) (d : finrank ℂ D = 2)
    (m : z ∈ D) (e : ∃ U : Submodule ℂ (Words 40), finrank ℂ U ≤ 1 ∧
      ∀ a ∈ D, LinearMap.range (Cub.reads F s a) ≤ U) : s.card ≤ 5 := by
  obtain ⟨U,du,k⟩ := e
  have x : rk (Cub.reads F s z) ≤ 1 := (Submodule.finrank_mono (k _ m)).trans du
  by_cases low : ∀ i ∈ s, rk (axisMap F i) ≤ 1
  · obtain ⟨v,nv,a⟩ := low_axis p x low
    exact pays_row c nv a d du k
  push Not at low
  obtain ⟨i,hi,h⟩ := low
  have turn_eq (j) : (turn F).left j = F.right j := LinearMap.ext (Column.turn_left _ _)
  apply repeats (turn_correct c) (i := i)
  · rw [turn_eq,← Matrix.rank_transpose]
    exact h
  intro j hj
  rw [turn_eq,turn_eq]
  exact high_axis p x hi h j hj

end Rank41.Minor

#print axioms Rank41.Minor.one_price

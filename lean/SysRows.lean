import SysSix

/-! # The physical row inequality at an arbitrary point

The estimate applies directly to the original labels. It requires no
genericity assumption on the point and no choice of anchors. -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Pencil
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : Square ℂ ι} {G : Square ℂ κ} {D H : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y z w a b : V}

open Cub

section
variable [DecidableEq ι] {s : Finset ι} {v : V}

theorem essential_small (h : Correct F) (n : Fintype.card ι ≤ 40)
    (e : Essential F s v) (l : 2 ≤ finrank ℂ (directions F s v)) :
    finrank ℂ (isolated F (perp v) s) + finrank ℂ (directions F s v) < 10 := by
  by_contra! bad
  obtain ⟨a,r,m⟩ := e.bound h n l
  have d := perp_dim e.nz
  have p := isolated_dim F (perp v) s
  have q := isolated_dim F.transpose (ann (perp v)) sᶜ
  have b := ann_dim (perp v)
  rw [d] at p b
  have one : finrank ℂ (ann (perp v)) = 1 := Nat.add_left_cancel b
  rw [one] at q
  have i : finrank ℂ (isolated F.transpose (ann (perp v)) sᶜ) =
      finrank ℂ (directions F s v) := directions_dim F s e.nz
  rw [i] at q
  obtain ⟨u,G,y,c,_⟩ := crop h (perp v) s
  have x6 := (three_costs c d (iso_le _ _ _)).2.1
  have x7 := seven_cost c d (iso_le _ _ _)
  have x8 := eight_cost c d (iso_le _ _ _)
  have x9 := nine_cost c d (iso_le _ _ _)
  rw [Fintype.card_fin] at x6 x7 x8 x9
  have tot := s.card_compl_add_card
  have cases : finrank ℂ (directions F s v) = 2 ∨ finrank ℂ (directions F s v) = 3 := by omega
  rcases cases with k | k
  · have eq : finrank ℂ (ann (directions F s v)) = 2 := by
      have t := ann_dim (directions F s v)
      omega
    have g := reflect_correct F h
    have w := (projection_bound g n eq s).1 m
    have large : 7 ≤ finrank ℂ (isolated F (perp v) s) := by omega
    have t := output_kernel h e.nz (wide_ground h n d m large)
    have o := isolated_dim (reflect F).transpose (directions F s v) sᶜ
    rw [k] at o
    apply no_six g n eq (s := s) (by omega) (by omega)
    rw [ann_ann]
    omega
  have u0 := hyperplane_projection (transpose_correct h) n d sᶜ (by omega)
  have u1 := three_price h n e m (by omega) k
  omega

end

theorem physical_rows (h : Correct F) (n : Fintype.card ι ≤ 40) (nz : z ≠ 0)
    (d : 2 ≤ finrank ℂ H) {K : Submodule ℂ Mat4}
    (kill : ∀ M ∈ K, ∀ w ∈ H, send F M (vecMulVec z w) = 0) :
    finrank ℂ K + finrank ℂ H < 10 := by
  classical
  let s := Finset.univ.filter (fun i => ∃ w ∈ H, F.right i (vecMulVec z w) ≠ 0)
  have tr (i) (w : V) : F.transpose.left i (vecMulVec w z) = F.right i (vecMulVec z w) := by
    change F.right i (trMat (vecMulVec w z)) = _
    rw [tr_outer]
  have l : H ≤ directions F.transpose s z := by
    intro w hw i hi
    rw [tr]
    exact by_contradiction fun b => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,b⟩)
  have e : Essential F.transpose s z := by
    refine ⟨nz,?_⟩
    intro i hi
    obtain ⟨w,hw,a⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨w,l hw,by rwa [tr]⟩
  obtain ⟨t,ht,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show H ≠ ⊥ from fun b => by rw [b,finrank_bot] at d; omega)
  have sub : K.map trMat ≤ isolated F.transpose (perp z) s := by
    rintro _ ⟨M,hM,rfl⟩
    have u := recover F h M (vecMulVec z t)
    rw [kill M hM _ ht,map_zero,mul_vecMulVec,eq_comm,vecMulVec_eq_zero] at u
    have mx := u.resolve_right nt
    apply (isolated_iff _ _ _ _).mpr
    constructor
    · intro a
      change z ⬝ᵥ M.transpose *ᵥ a = 0
      rw [mulVec_transpose,dotProduct_comm,← dotProduct_mulVec,mx,dotProduct_zero]
    intro i hi
    obtain ⟨w,hw,b⟩ := (Finset.mem_filter.mp hi).2
    change F.left i M.transpose.transpose = 0
    rw [transpose_transpose]
    exact (mul_eq_zero.mp (congrFun (kill M hM w hw) i)).resolve_right b
  have k := Submodule.finrank_mono sub
  rw [tr_dim] at k
  have p := Submodule.finrank_mono l
  exact (Nat.add_le_add k p).trans_lt (essential_small (transpose_correct h) n e (d.trans p))

end Rank41.Restriction

#print axioms Rank41.Restriction.essential_small
#print axioms Rank41.Restriction.physical_rows

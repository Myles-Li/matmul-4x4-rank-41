import BlockSpace
import SupportDeletion

/-! # Three independent second inputs on an inner plane -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] (G : Square ℂ ι) (D : Submodule ℂ V)
    (T : Submodule ℂ Mat4)

def CorrectOn : Prop := ∀ B ∈ T, ∀ M, G.eval M B = M * B

def pool : Submodule ℂ V where
  carrier := {w | ∀ v : V, vecMulVec v w ∈ LinearMap.range (out G)}
  zero_mem' := by intro v; rw [vecMulVec_zero]; exact Submodule.zero_mem _
  add_mem' := by
    intro a b ha hb v
    rw [vecMulVec_add]
    exact Submodule.add_mem _ (ha v) (hb v)
  smul_mem' := by
    intro c a ha v
    rw [vecMulVec_smul]
    exact Submodule.smul_mem _ _ (ha v)

theorem pool_contains (h : CorrectOn G T) : T ≤ rowsIn (pool G) := by
  intro B hb z v
  exact ⟨send G (vecMulVec v z) B,(h _ hb _).trans (vecMulVec_mul _ _ _)⟩

theorem pool_size (h : CorrectOn G T) (d : finrank ℂ D = 2)
    (col : T ≤ columnsIn D) (t : 3 ≤ finrank ℂ T) (small : Fintype.card ι < 12) :
    finrank ℂ (pool G) = 2 ∧ 8 ≤ rk (out G) := by
  have u := block_bound D _ T col (pool_contains G T h)
  have v := covers_block (pool G) (LinearMap.range (out G)) (fun a _ hw => hw a)
  have w := (out G).finrank_range_le
  rw [finrank_pi] at w
  have q := (v.trans w).trans_lt small
  rw [d] at u
  have a : finrank ℂ (pool G) = 2 := by omega
  rw [a] at v
  exact ⟨a,v⟩

theorem every_column (h : CorrectOn G T) (d : finrank ℂ D = 2)
    (col : T ≤ columnsIn D) (t : 3 ≤ finrank ℂ T) (small : Fintype.card ι < 12)
    (z : D) (hz : z ≠ 0) : ∃ w : V, w ≠ 0 ∧ vecMulVec z.val w ∈ T := by
  let H := pool G
  let U := columnsIn D ⊓ rowsIn H
  have two : finrank ℂ H = 2 := (pool_size G D T h d col t small).1
  have ub := block_bound D H U inf_le_left inf_le_right
  rw [two,d] at ub
  let L := (rowOuter z.val).domRestrict H
  have nj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w eq
    have v : vecMulVec z.val w.val = 0 := eq
    exact Subtype.ext ((vecMulVec_eq_zero.mp v).resolve_left (fun b => hz (Subtype.ext b)))
  have rank := LinearMap.finrank_range_of_inj nj
  rw [two] at rank
  have le : LinearMap.range L ≤ U := by
    rintro _ ⟨w,rfl⟩
    exact ⟨outer_columns z.property _,outer_rows _ w.property⟩
  obtain ⟨_,mem,⟨w,rfl⟩,ne⟩ := cross_nonzero (le_inf col (pool_contains G T h)) le
    (lt_of_le_of_lt ub (lt_of_lt_of_le (show 2 * 2 < 3 + 2 by decide) (Nat.add_le_add t rank.ge)))
  refine ⟨w.val,?_,mem⟩
  intro eq
  exact ne (congrArg L (show w = 0 from Subtype.ext eq) |>.trans (map_zero L))

def blocked (S : Set ι) : Submodule ℂ D where
  carrier := {z | ∀ M : Mat4, (∀ i ∉ S, G.left i M = 0) → M *ᵥ z.val = 0}
  zero_mem' := by intro M _; exact mulVec_zero M
  add_mem' := by
    intro a b ha hb M hm
    change M *ᵥ (a.val+b.val) = 0
    rw [mulVec_add,ha M hm,hb M hm,add_zero]
  smul_mem' := by
    intro c a ha M hm
    change M *ᵥ (c • a.val) = 0
    rw [mulVec_smul,ha M hm,smul_zero]

theorem avoid_blocks (d : finrank ℂ D = 2) :
    ∃ z : D, z ≠ 0 ∧ ∀ S, z ∈ blocked G D S → blocked G D S = ⊤ := by
  classical
  let W (S : Set ι) := if blocked G D S = ⊤ then (⊥ : Submodule ℂ D) else blocked G D S
  have no (S : Set ι) : W S ≠ ⊤ := by
    unfold W
    by_cases same : blocked G D S = ⊤
    · rw [if_pos same]
      intro e
      have a := congrArg (fun p : Submodule ℂ D => finrank ℂ p) e
      simp [d] at a
    · rw [if_neg same]
      exact same
  obtain ⟨z,hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W no
  refine ⟨z,fun e => hz ∅ (by rw [e]; exact Submodule.zero_mem _),?_⟩
  intro S h
  by_contra bad
  exact hz S (by simpa [W,bad] using h)

theorem plane_input_cost (h : CorrectOn G T) (d : finrank ℂ D = 2)
    (col : T ≤ columnsIn D) (t : 3 ≤ finrank ℂ T) : 12 ≤ Fintype.card ι := by
  by_contra! small
  obtain ⟨_,eight⟩ := pool_size G D T h d col t small
  obtain ⟨z,nz,g⟩ := avoid_blocks G D d
  obtain ⟨w,nw,b⟩ := every_column G D T h d col t small z nz
  let B := vecMulVec z.val w
  let S := {i | G.right i B = 0}
  have bz : z ∈ blocked G D S := by
    intro M hm
    have a : send G M B = 0 := by
      funext i
      by_cases e : G.right i B = 0
      · simp [e]
      · simp [hm i e]
    have eq : out G (send G M B) = M * vecMulVec z.val w := h _ b _
    rw [a,map_zero,mul_vecMulVec,eq_comm,vecMulVec_eq_zero] at eq
    exact eq.resolve_right nw
  let E := pack G B
  let P := applyMat.domRestrict (LinearMap.ker E)
  have kills (M : LinearMap.ker E) : D ≤ LinearMap.ker (P M) := by
    intro v hv
    have u : (⟨v,hv⟩ : D) ∈ blocked G D S := by rw [g S bz]; trivial
    apply u M.val
    intro i hi
    exact (mul_eq_zero.mp (congrFun (show send G M.val B = 0 from M.property) i)).resolve_right hi
  have inj : Function.Injective P := fun _ _ e => Subtype.ext (applyMat_inj e)
  have lim := rk_vanish P D kills
  rw [rk,LinearMap.finrank_range_of_inj inj,d,dimV] at lim
  have ineq := E.finrank_range_add_finrank_ker
  rw [dimM] at ineq
  let L := (out G).comp E
  have lb : rk L ≤ 4 := by
    have sub : LinearMap.range L ≤ LinearMap.range (colOuter w) := by
      rintro _ ⟨M,rfl⟩
      exact ⟨M *ᵥ z.val,(mul_vecMulVec M z.val w).symm.trans (h _ b _).symm⟩
    exact (Submodule.finrank_mono sub).trans ((colOuter w).finrank_range_le.trans dimV.le)
  have ar : LinearMap.range (E.domRestrict (LinearMap.ker L)) ≤ LinearMap.ker (out G) := by
    rintro _ ⟨M,rfl⟩
    exact M.property
  have r := Submodule.finrank_mono ar
  have k := rk_restrict L E
  have outdim := (out G).finrank_range_add_finrank_ker
  rw [finrank_pi] at outdim
  unfold rk at *
  omega

end Rank41

#print axioms Rank41.plane_input_cost

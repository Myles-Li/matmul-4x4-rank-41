import CubEffective

/-! # Additional cost of a two- or three-dimensional first kernel -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Square ℂ ι}
    {D H : Submodule ℂ V} {v : V} {s : Finset ι}

theorem count_three (h : Correct F) (n : Fintype.card ι ≤ 40)
    (s : Finset ι) (m : 16 ≤ s.card) (nv : v ≠ 0)
    (t : ∀ x ∈ perp v, 2 ≤ finrank ℂ (fiber (freeInputs F s) x))
    (k : finrank ℂ (directions F s v) = 3) :
    1 ≤ rk (visible (reflect F) (ann (directions F s v)) s) := by
  let K := directions F s v
  have le : perp v ≤ ground F s :=
    fun x hx => has_column ((by decide : 0 < 2).trans_le (t x hx))
  have up : (isolated (reflect F).transpose K sᶜ).map trMat ≤ other F (perp v) s := by
    rintro _ ⟨B,b,rfl⟩
    have l (i) (hi : i ∉ s) : F.left i B = 0 := by
      have a := ((isolated_iff _ _ _ B).mp b).2 i (Finset.mem_compl.mpr hi)
      change F.left i B.transpose.transpose = 0 at a
      rwa [transpose_transpose] at a
    rw [other,isolated_iff]
    refine ⟨(Restriction.off_iff _ _).mpr (fun x hx =>
      (Restriction.off_iff _ _).mp (kill_ground F s h l) _ (le hx)),?_⟩
    intro i hi
    change F.left i B.transpose.transpose = 0
    rw [transpose_transpose,l i (Finset.mem_compl.mp hi)]
  have q := Submodule.finrank_mono up
  rw [tr_dim,directions_dim F s nv,k] at q
  have e : finrank ℂ K = 3 := k
  have a := ann_dim K
  have b : finrank ℂ (ann K) = 1 := by omega
  obtain ⟨r,G,c,d,_⟩ := crop (reflect_correct _ h) (ann K) s
  have l := on_line d b (iso_le _ _ _)
  have j := isolated_dim (reflect F) (ann K) s
  have w := isolated_dim (reflect F).transpose K sᶜ
  have p := s.card_compl_add_card
  rw [ann_ann] at c
  rw [b] at j
  rw [e] at w
  rw [Fintype.card_fin] at l
  change 1 ≤ rk (visible (reflect F) (ann K) s)
  omega

theorem Essential.price (e : Essential F s v) (h : Correct F)
    (n : Fintype.card ι ≤ 40)
    (t : ∀ x ∈ perp v, 2 ≤ finrank ℂ (fiber (freeInputs F s) x))
    (k : finrank ℂ (directions F s v) = 2 ∨ finrank ℂ (directions F s v) = 3) :
    3 ≤ rk (visible F (perp v) s) ∧
    (finrank ℂ (directions F s v) = 2 → 13 ≤ s.card) ∧
    (finrank ℂ (directions F s v) = 3 → 15 ≤ s.card ∧
      (16 ≤ s.card → 13 + rk (visible F (perp v) s) ≤ s.card)) := by
  obtain ⟨a,b,c⟩ := e.bound h n (by omega)
  refine ⟨a,?_,?_⟩
  · intro d
    have m := ann_dim (directions F s v)
    rw [d] at m
    have l := (projection_bound (reflect_correct F h) n
      (show finrank ℂ (ann (directions F s v)) = 2 from Nat.add_left_cancel m) s).1 c
    omega
  intro d
  exact ⟨by omega,fun u => by have p := count_three h n s u e.nz t d; omega⟩

end Rank41.Cub

#print axioms Rank41.Cub.Essential.price

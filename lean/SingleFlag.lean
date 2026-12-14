import SingleRegular

/-! # Choosing a live vector on the one-anchor constraint -/

noncomputable section
namespace Rank41.Three
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Restriction Pencil Filter Topology


variable {n : ℕ} {F : Square ℂ (Fin n)} {i : Fin n} {y : V}

theorem bare_flag (g : Good F i y) (hi : 2 ≤ (entries (F.left i)).rank) :
    ∃ x c, evalCol (F.left i) y x = 0 ∧ evalCol (F.left i) c x ≠ 0 ∧
      ∀ j, Independent F i j → evalCol (F.left j) y x ≠ 0 := by
  let A := entries (F.left i)
  have nc : ∃ c : V, A *ᵥ c ∉ ray (A *ᵥ y) := by
    by_contra! e
    have l : cols A ≤ ray (A *ᵥ y) := by rintro _ ⟨v,rfl⟩; exact e v
    have t := (Submodule.finrank_mono l).trans (dim_ray _)
    rw [dimCols] at t
    exact Nat.not_le_of_lt hi t
  obtain ⟨c,hc⟩ := nc
  obtain ⟨v,hv,nv⟩ := independent_test hc
  let U := LinearMap.ker (evalCol (F.left i) y)
  have kv : v ∈ U := by
    change F.left i (vecMulVec v y) = 0
    rw [read_outer]
    exact hv
  have av : evalCol (F.left i) c v ≠ 0 := by rw [evalCol_apply,read_outer]; exact nv.trans_ne one_ne_zero
  have pos : 0 < finrank ℂ U := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [Submodule.finrank_eq_zero.mp z,Submodule.mem_bot] at kv
    exact av (by rw [kv,map_zero])
  let P (j : Fin n) := LinearMap.ker ((evalCol (F.left j) y).domRestrict U)
  let H := Sum.elim P (fun _ : Unit => LinearMap.ker ((evalCol (F.left i) c).domRestrict U))
  obtain ⟨x,_,o⟩ := general_vector pos H
  refine ⟨x.val,c,x.property,?_,?_⟩
  · intro h
    exact av (show (⟨_,kv⟩ : U) ∈ H (.inr ()) from (o (.inr ()) h).symm ▸ Submodule.mem_top)
  intro j hj z
  obtain ⟨w,hw⟩ := g.pairs j hj (0,1)
  have w0 : w ∈ U := congrArg Prod.fst hw
  have w1 : evalCol (F.left j) y w = 1 := congrArg Prod.snd hw
  have a : (⟨_,w0⟩ : U) ∈ H (.inl j) := by rw [o (.inl j) z]; trivial
  exact one_ne_zero (w1.symm.trans a)

structure Patch (F : Square ℂ (Fin n)) (I : Finset (Fin n)) (β k : V) : Prop where
  correct : Correct F
  unit : β ⬝ᵥ k = 1
  off : ∀ j ∈ I, ∀ B ∈ columnsIn (perp β), F.left j B = 0
  base : ∀ j ∉ I, ∀ b : V, F.left j (vecMulVec k b) = 0
  extra : ∀ w : V, ∃ z, out F z = vecMulVec k w ∧
    ∀ i, z i ≠ 0 → i ∉ I ∧ F.left i ≠ 0 ∧ (entries (F.left i)).rank ≤ 1

def projectV (β k x : V) := x - (β ⬝ᵥ x) • k
variable {I : Finset (Fin n)} {β k : V}

theorem Patch.mem (p : Patch F I β k) (x : V) : projectV β k x ∈ perp β := by
  change β ⬝ᵥ (x - (β ⬝ᵥ x) • k) = 0
  rw [dotProduct_sub,dotProduct_smul,p.unit,smul_eq_mul,mul_one,sub_self]

theorem Patch.same (p : Patch F I β k) (hj : i ∉ I) (x y : V) :
    evalCol (F.left i) y (projectV β k x) = evalCol (F.left i) y x := by
  rw [projectV,map_sub,map_smul,evalCol_apply _ k,p.base _ hj,smul_zero,sub_zero]

end Rank41.Three

#print axioms Rank41.Three.bare_flag

import ColumnMaps

/-! # Finite support avoidance for one column -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

variable {ι : Type} [Fintype ι] (F : Square ℂ ι) (y : V)

noncomputable def blind (S : Set ι) : Submodule ℂ (perp y) where
  carrier := {z | ∀ M : M4 ℂ, (∀ i ∉ S, F.left i M = 0) → restrictY y M z = 0}
  zero_mem' := fun M _ => map_zero _
  add_mem' := fun ha hb M m => by rw [map_add,ha M m,hb M m,add_zero]
  smul_mem' := fun c _ ha M m => by rw [map_smul,ha M m,smul_zero]

noncomputable def dark (B : M4 ℂ) := {i | F.right i B = 0}

theorem blind_rank (h : Correct F) {v : V} (yv : y ⬝ᵥ v = 1) (det : Detects F y)
    {B : M4 ℂ} (ne : B ≠ 0) :
    finrank ℂ (unseen F B) ≤ (finrank ℂ (perp y) - finrank ℂ (blind F y (dark F B))) * 4 := by
  let L := (restrictY y).domRestrict (unseen F B)
  have b : ∀ M, blind F y (dark F B) ≤ LinearMap.ker (L M) := by
    intro M z hz
    apply hz M.val
    intro i hi
    have a := congrFun (show send F M.val B = 0 from M.property) i
    exact (mul_eq_zero.mp a).resolve_right hi
  have c := rk_vanish L _ b
  rw [rk,LinearMap.finrank_range_of_inj (unseen_injective h yv det ne),
    show finrank ℂ V = 4 by simp [V,V4]] at c
  exact c

theorem blind_mem (h : Correct F) (z : perp y) {w : V} (nw : w ≠ 0) :
    z ∈ blind F y (dark F (vecMulVec z.val w)) := by
  intro M hm
  have a : send F M (vecMulVec z.val w) = 0 := by
    funext i
    by_cases e : F.right i (vecMulVec z.val w) = 0
    · simp [e]
    · simp [hm i e]
  have hit := recover F h M (vecMulVec z.val w)
  rw [a,map_zero,mul_vecMulVec,eq_comm,vecMulVec_eq_zero] at hit
  exact hit.resolve_right nw

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

omit [FiniteDimensional ℂ X] in
theorem choose_direction {κ : Type} [Finite κ] [Nonempty κ]
    (p : κ → Submodule ℂ X) (d : finrank ℂ X = 3) :
    ∃ z : X, z ≠ 0 ∧ ∀ i, z ∈ p i → 3 ≤ finrank ℂ (p i) := by
  classical
  let a := fun i => if finrank ℂ (p i) < 3 then p i else ⊥
  have h (i) : a i ≠ ⊤ := by
    have t : finrank ℂ (a i) < 3 := by
      unfold a
      by_cases q : finrank ℂ (p i) < 3
      · rw [if_pos q]; exact q
      · rw [if_neg q,finrank_bot]; decide
    intro e
    rw [e,finrank_top,d] at t
    omega
  obtain ⟨z,hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top a h
  refine ⟨z,fun e => hz (Classical.arbitrary κ) (by rw [e]; exact Submodule.zero_mem _),?_⟩
  intro i hi
  by_contra! m
  exact hz i (by simpa only [a,if_pos m] using hi)

theorem choose_plane {κ : Type} [Finite κ] [Nonempty κ]
    (p : κ → Submodule ℂ X) (d : finrank ℂ X = 3) :
    ∃ a b : X, a ≠ 0 ∧ (∀ i, a ∈ p i → 2 ≤ finrank ℂ (p i)) ∧
      ∀ t : ℂ, b - t • a ≠ 0 ∧ ∀ i, b - t • a ∈ p i → 2 ≤ finrank ℂ (p i) := by
  obtain ⟨a,ha,z⟩ := choose_direction p d
  let A := Submodule.span ℂ {a}
  let q := fun i => if finrank ℂ (p i) < 2 then p i ⊔ A else A
  obtain ⟨b,_,w⟩ := choose_direction q d
  have ad : finrank ℂ A = 1 := finrank_span_singleton ha
  have miss (i) : b ∉ q i := by
    intro hb
    have bad := w i hb
    unfold q at bad
    by_cases h : finrank ℂ (p i) < 2
    · rw [if_pos h] at bad
      have u := Submodule.finrank_sup_add_finrank_inf_eq (p i) A
      omega
    · rw [if_neg h] at bad
      omega
  have ta (t : ℂ) : t • a ∈ A := Submodule.mem_span_singleton.mpr ⟨t,rfl⟩
  refine ⟨a,b,ha,fun i hi => by have l := z i hi; omega,?_⟩
  intro t
  constructor
  · intro h
    apply miss (Classical.arbitrary κ)
    rw [sub_eq_zero.mp h]
    unfold q
    by_cases s : finrank ℂ (p (Classical.arbitrary κ)) < 2
    · rw [if_pos s]; exact Submodule.mem_sup_right (ta t)
    · rw [if_neg s]; exact ta t
  · intro i hi
    by_contra! lo
    apply miss i
    unfold q
    rw [if_pos lo]
    exact Submodule.mem_sup.mpr ⟨_,hi,_,ta t,sub_add_cancel _ _⟩

end Rank41

#print axioms Rank41.blind_rank
#print axioms Rank41.choose_plane

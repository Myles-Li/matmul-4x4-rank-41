import TwoSided
import BlindColumns

/-! # A line with no invisible first matrix -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Filter Topology


variable {ι : Type} [Fintype ι]

def blindAll (F : Square ℂ ι) (s : Set ι) : Submodule ℂ V where
  carrier := {z | ∀ M : Mat4, (∀ i ∉ s, F.left i M = 0) → M *ᵥ z = 0}
  zero_mem' := fun M _ => mulVec_zero _
  add_mem' := fun ha hb M m => by rw [mulVec_add,ha M m,hb M m,add_zero]
  smul_mem' := fun c _ ha M m => by rw [mulVec_smul,ha M m,smul_zero]

def Sees (F : Square ℂ ι) (z : V) : Prop :=
  ∀ w : V, w ≠ 0 → finrank ℂ (unseen F (vecMulVec z w)) = 0

theorem sees_of_outside {F : Square ℂ ι} (h : Correct F) {z : V}
    (o : Outside (blindAll F) z) : Sees F z := by
  intro w nw
  let B := vecMulVec z w
  let s := dark F B
  have m : z ∈ blindAll F s := by
    intro M hm
    have a : send F M (vecMulVec z w) = 0 := by
      funext i
      by_cases e : F.right i (vecMulVec z w) = 0
      · simp [e]
      · simp [hm i e]
    have hit := recover F h M (vecMulVec z w)
    rw [a,map_zero,mul_vecMulVec,eq_comm,vecMulVec_eq_zero] at hit
    exact hit.resolve_right nw
  have e : unseen F B = ⊥ := by
    apply bot_unique
    intro M hM
    rw [Submodule.mem_bot]
    apply applyMat_inj
    apply LinearMap.ext
    intro u
    have all : u ∈ blindAll F s := by rw [o s m]; exact Submodule.mem_top
    rw [map_zero,LinearMap.zero_apply]
    apply all M
    intro i hi
    exact (mul_eq_zero.mp (congrFun (show send F M B = 0 from hM) i)).resolve_right hi
  exact e.symm ▸ (finrank_bot ℂ Mat4)

def bothInto (A N : Mat4) (L : Submodule ℂ V) :=
  L.comap A.mulVecLin ⊓ L.comap N.mulVecLin

theorem good_line {κ : Type} [Finite κ] {A N : Mat4} {H : κ → Submodule ℂ V} {y : V}
    (cover : cols A ⊔ cols N = ⊤) (o : Outside (fun i => bothInto A N (H i)) y) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), Outside H (A *ᵥ y + t • (N *ᵥ y)) := by
  apply eventually_all.mpr
  intro i
  by_cases a : A *ᵥ y ∈ H i
  · by_cases b : N *ᵥ y ∈ H i
    · have f : bothInto A N (H i) = ⊤ := o i ⟨a,b⟩
      have al (u : V) : u ∈ bothInto A N (H i) := by rw [f]; exact Submodule.mem_top
      have top : H i = ⊤ := top_unique (cover ▸
        (show cols A ⊔ cols N ≤ H i from sup_le
          (by rintro _ ⟨v,rfl⟩; exact (al v).1) (by rintro _ ⟨v,rfl⟩; exact (al v).2)))
      exact Eventually.of_forall fun _ _ => top
    filter_upwards [escape_along _ b (A *ᵥ y)] with _ h using fun k => (h k).elim
  · have z : step (A *ᵥ y) (N *ᵥ y) 0 ∉ H i := by simpa using a
    have e : ∀ᶠ t in 𝓝 (0 : ℂ), step (A *ᵥ y) (N *ᵥ y) t ∉ H i :=
      (cont_step _ _).continuousAt ((H i).closed_of_finiteDimensional.isOpen_compl.mem_nhds z)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds e] with _ h using fun k => (h k).elim

end Rank41.Pencil

#print axioms Rank41.Pencil.sees_of_outside
#print axioms Rank41.Pencil.good_line
